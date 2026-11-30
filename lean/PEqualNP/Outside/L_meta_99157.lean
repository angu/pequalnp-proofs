import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99157

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 15]⟩], 19⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem sz : ckt.size ≤ 14 := by decide

theorem rb : (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), ckt.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) := by
  intro k g hk a ha
  have hlen : ckt.gates.length = 14 := rfl
  have h1 : k < 14 := by
    by_contra h
    have h2 : ckt.gates[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [h2] at hk
    cases hk
  interval_cases k <;> simp [ckt] at hk <;> subst g <;> simp at ha <;> omega

theorem ev1 : (∀ x : Fin 6 → Bool, (ckt.wires (List.ofFn x)).getD 18 false = (1251813088468926463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide

theorem ev2 : (∀ x : Fin 6 → Bool, (ckt.wires (List.ofFn x)).getD 19 false = (16186113673593356288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide

end PEqualNP.Outside.L_meta_99157

theorem PEqualNP.Outside.L_meta_99157 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1251813088468926463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16186113673593356288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) :=
  ⟨PEqualNP.Outside.L_meta_99157.ckt, PEqualNP.Outside.L_meta_99157.fan, PEqualNP.Outside.L_meta_99157.sz, PEqualNP.Outside.L_meta_99157.rb, 18, 19, by decide, by decide, PEqualNP.Outside.L_meta_99157.ev1, PEqualNP.Outside.L_meta_99157.ev2⟩
