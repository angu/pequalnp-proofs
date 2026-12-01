import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120048

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩], 20⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 ckt := by decide

theorem sz : ckt.size ≤ 11 := by decide

theorem ev : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325766 (5 * i.val + j.val)) ckt := by decide

end PEqualNP.Outside.L_meta_120048

theorem PEqualNP.Outside.L_meta_120048 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325766 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_120048.ckt, PEqualNP.Outside.L_meta_120048.fan, PEqualNP.Outside.L_meta_120048.rb, PEqualNP.Outside.L_meta_120048.sz, PEqualNP.Outside.L_meta_120048.ev⟩
