module

public meta import DeterministicInsertion.Extensions

open DeterministicInsertion DeterministicInsertion.Extension

set_option linter.hashCommand false

private meta def lineDistance (a b : ℕ) : BinaryDistance := ⟨a-b+(b-a),1⟩

private meta def smallStream (xs : List ℕ) : Option (StreamState ℕ) :=
  (binaryStream lineDistance 7 2 xs).map fun a => a.2.2

private meta def cells (a : StreamState ℕ) : Layout ℕ :=
  a.layoutWith (binaryReservation 7 2)

-- A zero-cost prefix becomes the sealed prefix. Another copy fills the first
-- batch, and the next copy begins a new batch in the same epoch.
#guard
  match smallStream [0,0], smallStream [0,0,1], smallStream [0,0,1,1],
      smallStream [0,0,1,1,1], smallStream [0,0,1,1,1,32] with
  | some a, some b, some c, some d, some e =>
      a.batches.isEmpty &&
      b.sealed == cells a &&
      (c.batches.head?.map Batch.used) == some 2 &&
      (d.batches.head?.map Batch.number) == some 2 &&
      (e.batches.head?.map Batch.number) == some 1 &&
      (cells b).all (cells c).contains &&
      (cells c).all (cells d).contains &&
      (cells d).all (cells e).contains &&
      ((cells e).word.mergeSort (· ≤ ·)) == [0,0,1,1,1,32]
  | _, _, _, _, _ => false

#guard binaryArray lineDistance 1 4 [2,0,2] == some [(0,2),(1,0),(2,2)]

#guard
  let n := binaryCutoff 1
  match binaryArray lineDistance 1 n [0,0,1], binaryArray lineDistance 1 n [0,0,1,1] with
  | some a, some b => a.all b.contains && b.length == 4 && (b.map Prod.fst).any (4 ≤ ·)
  | _, _ => false

#guard
  binaryBand ⟨3,2⟩ == some (some 1) &&
  binaryBand ⟨299,200⟩ == some (some 0) &&
  binaryBand ⟨0,0⟩ == none

-- A collision takes the overflow slot, leaving the other preferred slot for a later request.
#guard
  let C : Routing ℕ := ⟨2,2,fun _ _ => 0,fun _ a => a⟩
  let l : List (CopyId ℕ) := [⟨0,0⟩,⟨0,1⟩]
  let read (r : List (CopyId ℕ)) := (C.sortedCells r 1).map fun a => (a.1.serial,a.2)
  read l == [(0,0),(1,2)] && read (l ++ [⟨1,2⟩]) == [(0,0),(2,1),(1,2)]
