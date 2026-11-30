import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
import RupShared

/-! Link selected input clauses to the exact balanced-cap reduction. -/

open Std.Sat Std.Tactic.BVDecide
open private E982C.Shape E982C.Shape.eqv E982C.Shape.ord E982C.Shape.trans E982C.Shape.classes E982C.Shape.side E982C.Shape.acute E982C.Shape.four
  E982C.Atom E982C.enc E982C.genA E982C.block E982C.block_sound from
  OMAReductions.R_Erdos982_erdos_982_R1
open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits from
  OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
open OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf from
  OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

namespace OMAProof.BalancedCaps982
open Data
private def full : CNF Nat := OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf 4 8

private def caps : List (E982C.Atom 12 × Bool) :=
  OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits 0 4 ++
  OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits 4 8 ++
  OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.capLits 8 0

private def blockOfCode (x : Nat) : E982C.Shape 12 × Nat :=
  let a := x / 8 % 256
  let b := x / 2048 % 256
  let c := x / 524288
  let vertex (v : Nat) : Fin 12 := Fin.ofNat _ v
  let pair (v : Nat) : Fin 12 × Fin 12 := (vertex (v / 12), vertex v)
  let vertices (mask : Nat) := (List.finRange 12).filter (fun v => mask.testBit v.val)
  match x % 8 with
  | 0 => (E982C.Shape.eqv (pair a) (pair b) (pair c), 0)
  | 1 => (E982C.Shape.ord (pair a) (pair b), c)
  | 2 => (E982C.Shape.trans (pair a) (pair b) (pair c), 0)
  | 3 => (E982C.Shape.classes (vertex a) (vertices (b + 256*c)), 0)
  | 4 => (E982C.Shape.side (vertex (a%16)) (vertex (a/16)) (vertex (b%16)) (vertex (b/16)), 0)
  | 5 => (E982C.Shape.acute (vertex a) (pair b), c)
  | _ => (E982C.Shape.four (vertices (a + 256*b)), 0)

private def decode (i : Nat) : Option (CNF.Clause (E982C.Atom 12)) :=
  if i % 8 = 7 then caps[i / 8]?.map (fun l => [l])
  else
    let (term, index) := blockOfCode i
    (E982C.block 5 term)[index]?


private def inputOK (i : Nat) : Bool :=
  match decode (inputShape i) with
  | none => false
  | some cs =>
    let desired := cs.map (fun (atom, sign) => (E982C.enc atom, sign))
    ((clause i).map (fun c => (origIndex (c/2), c%2 == 0))) == desired

private theorem geometry_sound {i : Nat} {a : Nat → Bool} (hf : full.eval a = true)
    (h : inputOK i = true) : evalClause (a ∘ origIndex) (clause i) = true := by
  cases e : decode (inputShape i) with
  | none => simp [inputOK, e] at h
  | some cs =>
    rw [inputOK, e] at h
    have hEq := eq_of_beq h
    rw [full, OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf, CNF.eval_relabel] at hf
    unfold CNF.eval at hf
    have hm : cs ∈ ((E982C.genA 12 5).clauses.toList ++ caps.map (fun l => [l])).toArray := by
      rw [List.mem_toArray]
      unfold decode at e
      split at e
      · apply List.mem_append_right
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp e
        exact List.mem_map.mpr ⟨l, List.mem_of_getElem? hl, rfl⟩
      · apply List.mem_append_left
        exact Array.mem_toList_iff.mpr (E982C.block_sound 5 (blockOfCode (inputShape i)).1 (List.mem_of_getElem? e))
    have hh := Array.all_eq_true_iff_forall_mem.mp hf _ hm
    calc
      evalClause (a ∘ origIndex) (clause i) =
          ((clause i).map (fun l => (origIndex (l/2), l%2 == 0))).any
            (fun p => a p.1 == p.2) := by
        rw [List.any_map]
        rfl
      _ = true := by
        rw [hEq, List.any_map]
        unfold CNF.Clause.eval at hh
        convert hh using 2
        funext p
        cases p
        rfl

def checkInput : Nat → Bool := inputOK

theorem checked (hasInput : Checked checkInput 0 3887)
    (hasProof : Checked checkRow 3887 10423) : OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H4 := by
  change full.Unsat
  intro a
  cases h : full.eval a
  · rfl
  · have all : ∀ i < 10423, evalClause (a ∘ origIndex) (clause i) = true := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        by_cases h' : i < 3887
        · exact geometry_sound h (hasInput _ (Nat.zero_le _) h')
        · exact rowOK_sound (fun j hj => ih j hj (by omega)) (hasProof _ (by omega) hi)
    have last : clause 10422 = [] := by decide +kernel
    have absurd := all 10422 (by decide)
    rw [last] at absurd
    contradiction

end OMAProof.BalancedCaps982
