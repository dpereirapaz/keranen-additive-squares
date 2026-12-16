module

public import KeranenAdditive.Basic

@[expose] public section

/-
  The contraction bound used in the induction, in integer arithmetic only:
  ‖M d‖² ≥ 49 ‖d‖² for every integer vector d, via an explicit sum-of-squares identity.
-/
namespace KeranenAdditive

/-- Row c of M applied to d (M c d as computed in `M_values`). -/
def Mv (c : Nat) (d0 d1 d2 d3 : Int) : Int :=
  match c with
  | 0 => 19 * d0 + 18 * d1 + 27 * d2 + 21 * d3
  | 1 => 21 * d0 + 19 * d1 + 18 * d2 + 27 * d3
  | 2 => 27 * d0 + 21 * d1 + 19 * d2 + 18 * d3
  | _ => 18 * d0 + 27 * d1 + 21 * d2 + 19 * d3

theorem Mv_eq (c : Nat) (hc : c < 4) (d0 d1 d2 d3 : Int) :
    Mv c d0 d1 d2 d3 = (M c 0 : Int) * d0 + M c 1 * d1 + M c 2 * d2 + M c 3 * d3 := by
  have hM := M_values
  obtain ⟨h00, h10, h20, h30, h01, h11, h21, h31, h02, h12, h22, h32, h03, h13, h23, h33⟩ := hM
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [Mv, *]

/-- Sum-of-squares identity: 4‖Md‖² − 196‖d‖² = 7176 (Σd)² + 48((d₀−d₂)² + (d₁−d₃)²). -/
theorem sos (d0 d1 d2 d3 : Int) :
    4 * (Mv 0 d0 d1 d2 d3 ^ 2 + Mv 1 d0 d1 d2 d3 ^ 2 + Mv 2 d0 d1 d2 d3 ^ 2 + Mv 3 d0 d1 d2 d3 ^ 2)
      - 196 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2)
      = 7176 * (d0 + d1 + d2 + d3) ^ 2 + 48 * ((d0 - d2) ^ 2 + (d1 - d3) ^ 2) := by
  simp only [Mv]
  grind

/-- **Contraction.** ‖M d‖² ≥ 49 ‖d‖² for every integer vector d. -/
theorem contraction (d0 d1 d2 d3 : Int) :
    49 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) ≤
      Mv 0 d0 d1 d2 d3 ^ 2 + Mv 1 d0 d1 d2 d3 ^ 2 + Mv 2 d0 d1 d2 d3 ^ 2 + Mv 3 d0 d1 d2 d3 ^ 2 := by
  have h := sos d0 d1 d2 d3
  have sq (x : Int) : 0 ≤ x ^ 2 := Int.sq_nonneg x
  have h1 := sq (d0 + d1 + d2 + d3)
  have h2 := sq (d0 - d2)
  have h3 := sq (d1 - d3)
  omega

end KeranenAdditive
