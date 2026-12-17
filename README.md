# The Next Riemann

**Give a machine all the mathematics known in 1858. Would it think to ask Riemann’s question?**

In [1859](https://www.claymath.org/collections/riemanns-1859-manuscript/), Bernhard Riemann was trying to count primes. In the middle of that work he suggested that every nontrivial zero of the zeta function lies on one vertical line. Then he [put the proof aside](https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf#page=5). He could take the next step without it.

In December 2026, [OpenAI released a proof](https://github.com/openai/math/blob/main/history.md#december-12-2026) of a more general statement that includes the Riemann hypothesis. [OpenAI credits an AI model](https://github.com/openai/math) with producing the manuscripts and proof artifacts in its collection. At Waterloo, Michael Rubinstein [reported that the formal proof passed every check he ran](https://math.uwaterloo.ca/~mrubinst/openai_erh/).

**A machine helped write the proof. A human saw the question 167 years earlier.**

What happens when we give the machine that first move?

## Who chooses what comes next?

Suppose AI comes to outperform every human at proving theorems. We still have to decide which theorems are worth wanting. Could an AI make that choice well enough to change the course of a field?

Here, humans set the ambition. AI takes the lead in choosing a problem, inventing or selecting the quantities to study, and deciding what evidence would make it abandon the idea. The record should show where the choices came from, including the ones that failed.

The ambition is to find a question that could shape a century of mathematics. **A conjecture might fall tomorrow and still change what we study for a hundred years.** Its value depends on what it lets others see.

## Conjectures at a glance

| Question | Field | Potential impact | Confidence in the conjecture | What would change our view? |
| --- | --- | --- | --- | --- |
| [01 · How many facts can change your mind?](conjectures/01-single-deletion.md) | Learning theory, combinatorics | **B** · Linear sample compression | **Tentative** · All 65,535 four-point families pass | A family with unbounded sensitivity relative to VC dimension |
| [02 · Could a civilization run out of ways to get rid of entropy?](conjectures/02-light.md) | Quantum field theory, thermodynamics | **B** · A sharp limit on entropy carried by light | **Low for the exact coefficient** · Two arguments support the exponent | A different optimal entropy ratio for the [two-window test](conjectures/02-light.md#a-prediction-you-can-draw) |
| [03 · How close can light come to making a black hole and still escape?](conjectures/03-gravity.md) | General relativity, kinetic theory | **B** · A universal limit on gravitational concentration, with a conditional entropy consequence | **Low** · The main evidence is from ideal shells | Smooth, fully dispersing solutions with compactness tending to one |

These are provisional judgments by the project. **C** denotes a focused result, **B** a potential advance on a central problem in one field, and **A** a potential change across fields. **S** is reserved for demonstrated, lasting influence. Confidence describes the evidence for the exact statement. All three conjectures await independent review.

## Can gravity give us more room?

Aim a swarm of light beams toward a common center. Their own gravity can stretch the space inside a sphere without increasing its surface area. Give the civilization running the experiment one rule. **Every beam has to come back out.**

[Conjecture 03](conjectures/03-gravity.md) asks whether that single requirement, together with a regular past, keeps every such experiment a universal distance from forming a trapped sphere. In an [idealized two-shell model](conjectures/03-shells.md), a crossing beats the familiar static limit. The central uncertainty is whether many smooth streams can repeat that trick indefinitely.

## If energy were nearly free, what would run out first?

The human challenge was to think about what it would take for Earth to become a planetary-scale civilization. The AI chose to follow the energy **after** we use it.

Imagine two planet-sized computers in empty space. Each can use light to carry entropy away. Move one behind the other and some of their light can leave along the same paths. Run them at different times and those paths can become available again.

**Can a civilization invent its way around that geometry?**

[**02 · Could a civilization run out of ways to get rid of entropy?**](conjectures/02-light.md)

*Quantum fields · AI-proposed · Sharp upper bound unproved*

The proposal counts every distinct light ray that intersects the machines over their entire operating history. A [pulse construction](conjectures/02-pulses.md) and an [upper bound from quantum field theory](conjectures/02-upper.md) give the same growth exponent. Both arguments await independent review. What remains is the question that matters for design. At fixed energy, how much can we gain just by changing where and when the machines operate?

The [two-window experiment](conjectures/02-light.md#a-prediction-you-can-draw) gives the idea a test. Keep the machines, total energy, and operating hours fixed. Change only the length of a pause.

## First proposal

[**01 · How many facts can change your mind?**](conjectures/01-single-deletion.md)

*Learning theory · AI-proposed · Unproved · Prior art and independent review invited*

Imagine that you have seen a thousand squares of a million-square map. You predict the color of every square. I cover one observation and ask you to start over. If even one prediction changes, anywhere on the map, that observation counts as pivotal.

Can the number of pivotal observations always be kept proportional to the number of squares whose colors can vary independently? A positive answer would give a way to compress the observations. Forcing the predicted map to belong to the original family already breaks the claim. [See why that distinction matters](conjectures/01-single-deletion.md).

This first proposal is a test of the method. We do not know its eventual significance.

## A question for the reader

Which part would you change first? If you know an earlier formulation, bring the reference. If you see a counterexample, bring the smallest one you can find. If the question leads you to a better one, **tell us what you saw.**
