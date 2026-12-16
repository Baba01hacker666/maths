# Rules for agents

You own exactly one folder (given by the user). Stay inside it.

## Start of every session
1. Read STATUS.md, your folder's README.md and NOTES.md.
2. Decide the next small step. Don't start something huge.

## While working
- Edit only your folder. You may ADD to Shared/ but never change or delete
  existing things in Shared/ or in other agents' folders.
- Reuse Mathlib and Shared/ before writing new lemmas. Search Mathlib first.
- Put definitions and theorem statements in Defs.lean, proofs in Proofs.lean.
- Never silently change the statement of a finished theorem. Add a new theorem
  instead and note why in NOTES.md.
- Every important theorem needs a docstring in plain English saying exactly
  what it claims.
- Prefer small lemmas over one huge proof.
- Don't use `native_decide`, custom `axiom`s, or `sorry` in finished work.
- Math claims you haven't proved (guesses, conjectures) go in README under
  "Conjectures / evidence", never stated as fact. Numerical checks can go in
  a `scripts/` subfolder of your tool.

## End of every session
1. Run `bash scripts/check.sh`. Fix errors in your folder.
2. README.md matches the Lean: new theorems are listed, and the line
   "What the main theorem says" is true and matches the Lean statement.
3. Update your row in STATUS.md (state, Lean status, date, next step).
4. Write in NOTES.md: what you did, dead ends, what to do next.
5. Commit: `git add -A && git commit -m "<Tool>: <what changed>"`.

## State meanings
- idea: only text, no Lean yet
- in progress: Lean exists, may contain sorry
- working: builds, no sorry, README up to date
- stuck: blocked, see NOTES.md
- abandoned: dropped, kept for reference

A tool may only be marked "working" if it has no `sorry` and passes check.sh.
