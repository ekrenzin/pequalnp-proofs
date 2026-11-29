import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74161

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [5, 15]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.and, [8, 14]⟩,
    ⟨GateOp.and, [9, 12]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74161

theorem PEqualNP.Outside.L_meta_74161 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983918 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_74161.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_74161.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
