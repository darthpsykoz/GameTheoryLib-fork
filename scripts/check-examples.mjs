// Which main theorems and which structures have no example? `node check.mjs` compares the answer
// with two lists in scripts/soundness/, which may only get shorter.
import { readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { root } from '../website/lib/catalog.mjs'

const dir = 'scripts/soundness/'
const lists = {
  theorems: dir + 'theorems-without-example.txt',
  structures: dir + 'structures-without-example.txt',
}

const headers = {
  theorems: `# Main theorems (those in Audit.lean) that no example, paper or test uses, directly or through
# another theorem. This list may only get shorter. Remove names with:
#   node check.mjs --update-examples`,
  structures: `# Structures for which scripts/soundness/Structures.lean finds no named example without hypotheses.
# Some have an example with hypotheses, or an anonymous one. This list may only get shorter. Remove
# names with:
#   node check.mjs --update-examples`,
}

const optIn = name => /^GameTheoryLib\.(Examples|Papers)(\.|$)/.test(name)

/** The declarations that can be reached from `start` along `uses`, including `start`. */
export function reachable(start, uses) {
  const seen = new Set(start)
  const todo = [...seen]
  while (todo.length) {
    for (const id of uses.get(todo.pop()) ?? []) {
      if (!seen.has(id)) {
        seen.add(id)
        todo.push(id)
      }
    }
  }
  return seen
}

/** The constants that the compiled tests name. Lean records them in `.ilean` files. */
function testReferences() {
  const found = new Set()
  const base = '.lake/build/lib/lean/tests/'
  const sources = readdirSync(root + 'tests', { recursive: true, encoding: 'utf8' })
    .filter(f => f.endsWith('.lean'))
  for (const file of sources) {
    const { references } = JSON.parse(readFileSync(root + base + file.replace(/lean$/, 'ilean'), 'utf8'))
    for (const key of Object.keys(references)) {
      const name = JSON.parse(key).c?.n
      if (name) found.add(name)
    }
  }
  return found
}

/** The main theorems of the library that are not used by an example, a paper or a test. */
export function theoremsWithoutExample(files, audit, tests) {
  const items = files.flatMap(m => m.items.map(d => ({ ...d, module: m.name })))
  const uses = new Map(items.map(d => [d.id, d.resolvedUses]))
  const used = reachable([...items.filter(d => optIn(d.module)).map(d => d.id), ...tests], uses)
  const main = new Set([...audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m => m[1]))
  const theorems = items.filter(d => d.kind === 'Theorem' && main.has(d.id) && !optIn(d.module))
  return {
    total: theorems.length,
    missing: theorems.map(d => d.id).filter(id => !used.has(id)).sort(),
  }
}

/** Compare the names with the list in the repository. Returns what is wrong, as text. */
export function compare(kind, missing, listed) {
  const errors = []
  for (const id of missing.filter(id => !listed.includes(id))) {
    errors.push(`${id}: no example. Use it in tests/ or in GameTheoryLib/Examples/.`)
  }
  for (const id of listed.filter(id => !missing.includes(id))) {
    errors.push(`${id}: has an example now, or a new name. Run \`node check.mjs --update-examples\` to shorten ${lists[kind]}.`)
  }
  return errors
}

function readList(kind) {
  return readFileSync(root + lists[kind], 'utf8').split(/\r?\n/).filter(s => s && !s.startsWith('#'))
}

/** `structures` is the output of scripts/soundness/Structures.lean. */
export function checkExamples(structures, update = false) {
  const { files } = JSON.parse(readFileSync(root + 'website/catalog.json', 'utf8'))
  const theorems = theoremsWithoutExample(files, readFileSync(root + 'Audit.lean', 'utf8'), testReferences())
  const done = structures.match(/^DONE (\d+) structures$/m)
  if (!done || !theorems.total) throw new Error('The search for examples did not finish.')
  const missing = {
    theorems: theorems.missing,
    structures: [...structures.matchAll(/^NONE (\S+)$/gm)].map(m => m[1]).sort(),
  }
  console.log(`${theorems.missing.length} of ${theorems.total} main theorems and ` +
    `${missing.structures.length} of ${done[1]} structures have no example.`)
  const errors = []
  for (const kind of Object.keys(lists)) {
    let listed = readList(kind)
    if (update) {
      // Only remove names. A new name without an example stays an error.
      listed = listed.filter(id => missing[kind].includes(id))
      writeFileSync(root + lists[kind], [headers[kind], ...listed, ''].join('\n'))
    }
    errors.push(...compare(kind, missing[kind], listed))
  }
  return errors
}
