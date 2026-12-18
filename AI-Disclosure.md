# AI Use Disclosure

## Project

Leanproject1 is a Lean 4 project focused on specifying and proving the
correctness of Dijkstra's shortest-path algorithm.

## How AI assistance was used

An AI assistant was used interactively during development to:

- Draft a Lean structure for a finite directed weighted graph, including a
  finite vertex set, outgoing weighted edges, and an edge-endpoint membership
  property.
- Explain design choices for Dijkstra state, distance initialization, and
  representing neighboring vertices and edge weights.
- Explain Lean syntax and concepts used in the code, including `List.map`,
  anonymous functions (`fun`), and pair projections (`Prod.fst` and
  `Prod.snd`).
- Answer questions about Dijkstra's graph and state representations.

AI-generated code and explanations were provided as development assistance.
They should not be treated as proof of correctness; the project author is
responsible for reviewing, adapting, and validating the code and proofs.

## Project-specific instruction

The project-wide agent instructions in [Agents.md](./Agents.md) ask agents not
to provide unsolicited suggestions; the user will consult them when help is
needed.
