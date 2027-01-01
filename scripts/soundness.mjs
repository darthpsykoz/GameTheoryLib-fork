// Slow checks of the compiled library. They need a build (`node check.mjs`) and about 12 GB of memory.
//   node scripts/soundness.mjs                  both checks
//   node scripts/soundness.mjs --only=checker   every proof again, with an independent checker
//   node scripts/soundness.mjs --only=search    a search for contradictory hypotheses
import { spawn } from 'node:child_process'
import { createWriteStream, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { availableParallelism, tmpdir } from 'node:os'
import { delimiter, join } from 'node:path'
import { parseArgs } from 'node:util'
import { resolveLeanEnv, root } from '../website/lib/catalog.mjs'

const { values } = parseArgs({ options: { only: { type: 'string' }, shards: { type: 'string' } } })
if (values.only && !['checker', 'search'].includes(values.only)) {
  throw new Error(`Invalid --only value: ${values.only}`)
}
// Each part of the search needs about 5 GB.
const shards = Number.parseInt(values.shards ?? Math.min(2, availableParallelism()), 10)
if (!(shards >= 1)) throw new Error(`Invalid --shards value: ${values.shards}`)

const { bin, env } = resolveLeanEnv()
const tool = name => env.LEAN_SYSROOT ? join(env.LEAN_SYSROOT, 'bin', name) : name

/** Run a program. With `file`, its output goes there instead of into the result. */
function run(program, args, { extraEnv = {}, file } = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(program, args, {
      cwd: root, env: { ...env, ...extraEnv }, stdio: ['ignore', 'pipe', 'pipe'],
    })
    let output = ''
    let sink
    if (file) {
      sink = createWriteStream(file)
      child.stdout.pipe(sink)
    } else {
      child.stdout.on('data', chunk => { output += chunk })
    }
    child.stderr.on('data', chunk => { output += chunk })
    child.on('error', reject)
    child.on('close', status => {
      const finish = () => resolve({ status: status ?? 1, output })
      if (!sink || sink.writableFinished) finish()
      else sink.on('finish', finish)
    })
  })
}

async function search() {
  console.log(`\nSearching for contradictory hypotheses in ${shards} parts`)
  const results = await Promise.all(Array.from({ length: shards }, (_, i) =>
    run(bin, ['scripts/soundness/Contradictions.lean'],
      { extraEnv: { SHARD: String(i), SHARDS: String(shards) } })))
  for (const { output } of results) process.stdout.write(output)
  return results.every(r => r.status === 0 && /^DONE /m.test(r.output))
}

/** Export the declarations `names` of `modules` and check all their proofs with nanoda, which is a
 * type checker for Lean in Rust and shares no code with Lean's own kernel. */
async function accepts(dir, label, modules, names, extraEnv) {
  const file = join(dir, label + '.ndjson')
  const exported = await run(tool('leanexport'), [...modules, '--', ...names], { file, extraEnv })
  if (exported.status !== 0) throw new Error(`Cannot export ${label}:\n${exported.output}`)
  const config = join(dir, label + '.json')
  writeFileSync(config, JSON.stringify({
    export_file_path: file,
    permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    unpermitted_axiom_hard_error: true,
    num_threads: Math.min(2, availableParallelism()),
    nat_extension: true,
    string_extension: true,
    pp_to_stdout: false,
  }))
  return run(tool('nanoda_bin'), [config])
}

async function checker() {
  console.log('\nChecking all proofs with the independent checker nanoda')
  const dir = mkdtempSync(join(tmpdir(), 'gametheorylib-'))
  try {
    // It must reject a wrong proof that Lean's kernel did not look at.
    const compiled = await run(bin, ['-o', join(dir, 'FalseProof.olean'), 'scripts/soundness/FalseProof.lean'])
    if (compiled.status !== 0) throw new Error(compiled.output)
    const wrong = await accepts(dir, 'wrong', ['FalseProof'], ['falseProof'],
      { LEAN_PATH: env.LEAN_PATH + delimiter + dir })
    if (wrong.status === 0) throw new Error('The independent checker accepts a proof of False.')
    console.log(`The planted proof of False is rejected: ${wrong.output.trim().split('\n').slice(0, 2).join(' ').slice(0, 300)}`)

    const { files } = JSON.parse(readFileSync(root + 'website/catalog.json', 'utf8'))
    const ids = files.flatMap(m => m.items.map(d => d.id))
    // The exporter splits names at dots and does not read quoted names.
    const names = ids.filter(id => !/[«»\s]/.test(id))
    if (names.length < 0.99 * ids.length) throw new Error('Too many names that cannot be exported.')
    const result = await accepts(dir, 'library',
      ['GameTheoryLib', 'GameTheoryLib.Examples', 'GameTheoryLib.Papers'], names)
    process.stdout.write(result.output)
    if (result.status !== 0) return false
    console.log(`DONE ${names.length} of ${ids.length} public declarations and everything that they use`)
    return true
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

let ok = true
if (values.only !== 'search') ok = await checker() && ok
if (values.only !== 'checker') ok = await search() && ok
if (!ok) {
  console.error('\nSoundness check failed.')
  process.exit(1)
}
