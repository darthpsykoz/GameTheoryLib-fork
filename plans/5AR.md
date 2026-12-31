# 5AR implementation notes · Prices that sellers advertise

[`McRo94`](../REFERENCES.md), page 913, describes the model of Butters (1977) in words. It explains why sellers advertise all prices between two bounds. We do not have the paper of Butters, so the formula for the
prices and the proofs here are our own. For buyers who search, see [5AP](5AP.md) and [5AQ](5AQ.md).

A message costs $b$ and reaches one random buyer. A unit costs $c$, and a buyer pays at most $a$. The measure $A$ gives the number of messages per buyer, sorted by their prices. Sellers send messages as long as
a message earns at least its cost.

## The chance of a sale

With many buyers, the number of messages at one buyer has a Poisson law. So a buyer receives no message with a price below $p$ with the chance $\exp(-A(-\infty,p))$. If $m>0$ other messages per buyer have the
same price, then the message wins against them with the chance $(1-e^{-m})/m$. Lean takes this chance as the definition. It also proves that $`(1-1/n)^{m_n}`$ converges to $e^{-x}$ for $`m_n/n\to x`$.

## The prices

1. **No atoms.** We have $e^{-m}\le(1-e^{-m})/m<1$. If a price has a positive number of messages, then slightly lower prices earn almost the same per sale and win against all these messages. They would earn more than $b$.
2. **A lower bound.** So $(p-c)\exp(-A(-\infty,p])\le b$ for $p\in(c,a]$, with equality for almost all messages. This gives $A(-\infty,p]\ge\ln((p-c)/b)$.
3. **Equality.** Let $A(-\infty,p]>\max(0,\ln((p-c)/b))$. Then there is a message with a price $x\le p$ and equality in step 2, such that only few messages have a price between $x$ and $p$. But then
   $A(-\infty,p]$ is close to $\ln((x-c)/b)\le\ln((p-c)/b)$.
4. **Existence.** Sort the messages by their prices. The message at the position $u\in[0,\ln((a-c)/b)]$ has the price $c+be^u$.

If $b\ge a-c$, then the only equilibrium has no messages.

## The best number of messages

With $n$ messages per buyer, society gains $(a-c)(1-e^{-n})-bn$ per buyer. The best $n$ satisfies $(a-c)e^{-n}=b$, and this is the number in the equilibrium. The reason is that the message with the highest price $a$ only sells
to a buyer without another message, so it earns exactly what it gives to society.

`MathlibExtras/Atomless` holds step 3 for each finite measure on the line without atoms. 5AQ had a private version of this lemma for probability measures and now uses the shared one.

Not covered: buyers who receive messages and also search, messages to chosen buyers, and a finite number of sellers.
