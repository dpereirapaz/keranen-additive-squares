module

public import KeranenAdditive.Kernel.Loops
public import KeranenAdditive.Kernel.Triple
public import KeranenAdditive.Kernel.Dispatch

@[expose] public section

/-!
# The induction

Every nonzero `v` with coordinate sum in {−1, 0, 1} is realised with every context in `F(class v)`:
by strong induction on `‖v‖²`, from the base records (small `v`) or the closure records (the others).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KeranenAdditive.Kern
open KeranenAdditive V4

/-! ### Classes and representatives -/

theorem cls_mod85 (v : V4) :
    (v.sum = 0 → (cls v).toNat % 85 = 0) ∧ (v.sum = 1 → (cls v).toNat % 85 = 64) ∧
    (v.sum = -1 → (cls v).toNat % 85 = 21) := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [cls, V4.sum, DD]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

theorem cls_toNat (v : V4) : ((cls v).toNat : Int) = cls v ∧ (cls v).toNat < 43435 := by
  have := cls_range v; omega

theorem riOf_of_sum {v : V4} (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) :
    riOf (cls v).toNat < 3 ∧ (riOf (cls v).toNat = 1 ↔ v.sum = 1) ∧ (riOf (cls v).toNat = 2 ↔ v.sum = -1) := by
  obtain ⟨h0, h1, h2⟩ := cls_mod85 v
  simp only [riOf]
  rcases hs with h | h | h
  · rw [h2 h]; simp; omega
  · rw [h0 h]; simp; omega
  · rw [h1 h]; simp; omega

theorem rho_decomp {r : Nat} (h : riOf r < 3) : rhoOf (riOf r) + 85 * (r / 85) = r := by
  unfold riOf at *
  by_cases h0 : r % 85 = 0
  · rw [if_pos h0]; simp only [rhoOf, if_true]; omega
  · rw [if_neg h0] at h ⊢
    by_cases h1 : r % 85 = 64
    · rw [if_pos h1]; simp [rhoOf]; omega
    · rw [if_neg h1] at h ⊢
      by_cases h2 : r % 85 = 21
      · rw [if_pos h2]; simp [rhoOf]; omega
      · rw [if_neg h2] at h; omega

theorem repN_lt (ri j i : Nat) : repN ri j i < 256 := Nat.mod_lt _ (by decide)

theorem repOK_spec {ri j : Nat} (h : repOK ri j = true) (hri : ri < 3) :
    cls (vOf (repN ri j 0) (repN ri j 1) (repN ri j 2) (repN ri j 3)) = ((rhoOf ri + 85 * j : Nat) : Int) ∧
    (vOf (repN ri j 0) (repN ri j 1) (repN ri j 2) (repN ri j 3)).sum =
      (if ri = 1 then 1 else if ri = 2 then -1 else 0) := by
  simp only [repOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← clsN_eq]; simp only [clsN, D] at h1 ⊢; rw [h1]
  · simp only [vOf, V4.sum]
    rcases (show ri = 0 ∨ ri = 1 ∨ ri = 2 by omega) with rfl | rfl | rfl <;> simp at h2 ⊢ <;> omega

/-! ### Exceptional vectors -/

def excOK : Bool :=
  excL.all fun w =>
    decide (119 ≤ w % 256) && decide (w % 256 ≤ 137) && decide (119 ≤ w / 256 % 256) &&
    decide (w / 256 % 256 ≤ 137) && decide (119 ≤ w / 65536 % 256) && decide (w / 65536 % 256 ≤ 137) &&
    decide (w / 16777216 < 256) &&
    decide (norm2N (w % 256) (w / 256 % 256) (w / 65536 % 256) (w / 16777216) < 100)

theorem excOK_k : excOK = true := by decide +kernel

theorem excN_spec {V0 V1 V2 V3 : Nat} (h0 : V0 < 256) (h1 : V1 < 256) (h2 : V2 < 256) (h3 : V3 < 256)
    (h : excN V0 V1 V2 V3 = true) :
    119 ≤ V0 ∧ V0 ≤ 137 ∧ 119 ≤ V1 ∧ V1 ≤ 137 ∧ 119 ≤ V2 ∧ V2 ≤ 137 ∧ norm2N V0 V1 V2 V3 < 100 := by
  simp only [excN, List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, hwe⟩ := h
  have hk := excOK_k
  simp only [excOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  have := hk w hw
  have e0 : w % 256 = V0 := by omega
  have e1 : w / 256 % 256 = V1 := by omega
  have e2 : w / 65536 % 256 = V2 := by omega
  have e3 : w / 16777216 = V3 := by omega
  rw [e0, e1, e2, e3] at this
  omega

/-! ### Offset coordinates of a small vector -/

def wOf (x : Int) : Nat := (x + 128).toNat

theorem vOf_wOf (v : V4) (h0 : -128 ≤ v.a) (h1 : -128 ≤ v.b) (h2 : -128 ≤ v.c) (h3 : -128 ≤ v.d) :
    vOf (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = v := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [vOf, wOf, V4.mk.injEq] at *
  omega

/-! ### Strict decrease of the norm -/

theorem lagrange (v0 v1 v2 v3 e0 e1 e2 e3 : Int) :
    (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) * (e0 * e0 + e1 * e1 + e2 * e2 + e3 * e3)
      - (v0 * e0 + v1 * e1 + v2 * e2 + v3 * e3) * (v0 * e0 + v1 * e1 + v2 * e2 + v3 * e3) =
    (v0 * e1 - v1 * e0) * (v0 * e1 - v1 * e0) + (v0 * e2 - v2 * e0) * (v0 * e2 - v2 * e0)
      + (v0 * e3 - v3 * e0) * (v0 * e3 - v3 * e0) + (v1 * e2 - v2 * e1) * (v1 * e2 - v2 * e1)
      + (v1 * e3 - v3 * e1) * (v1 * e3 - v3 * e1) + (v2 * e3 - v3 * e2) * (v2 * e3 - v3 * e2) := by
  grind

/-- If `M d = v − e` with `‖v‖² ≥ 65` and `‖e‖² ≤ 2318`, then `‖d‖² < ‖v‖²`. -/
theorem norm_decrease {v e d : V4} (hd : d.mulM = v.sub e) (hn : 65 ≤ v.norm2) (he : e.norm2 ≤ 2318) :
    d.norm2 < v.norm2 := by
  have h49 := contr d
  rw [hd] at h49
  obtain ⟨v0, v1, v2, v3⟩ := v; obtain ⟨e0, e1, e2, e3⟩ := e
  simp only [V4.norm2, V4.sub] at *
  have hl := lagrange v0 v1 v2 v3 e0 e1 e2 e3
  have s1 := msq (v0 * e1 - v1 * e0); have s2 := msq (v0 * e2 - v2 * e0)
  have s3 := msq (v0 * e3 - v3 * e0); have s4 := msq (v1 * e2 - v2 * e1)
  have s5 := msq (v1 * e3 - v3 * e1); have s6 := msq (v2 * e3 - v3 * e2)
  generalize hN : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = N at *
  generalize hE : e0 * e0 + e1 * e1 + e2 * e2 + e3 * e3 = E at *
  generalize hS : v0 * e0 + v1 * e1 + v2 * e2 + v3 * e3 = S at *
  have hsq : (v0 - e0) * (v0 - e0) + (v1 - e1) * (v1 - e1) + (v2 - e2) * (v2 - e2) + (v3 - e3) * (v3 - e3)
      = N - 2 * S + E := by rw [← hN, ← hE, ← hS]; grind
  rw [hsq] at h49
  have hE0 : 0 ≤ E := by rw [← hE]; have := msq e0; have := msq e1; have := msq e2; have := msq e3; omega
  have hCS : S * S ≤ N * E := by omega
  -- if the norm did not decrease, then −S > 6N, so S² > 36 N² > N E
  by_cases hc : d.a * d.a + d.b * d.b + d.c * d.c + d.d * d.d < N
  · exact hc
  · exfalso
    have hS6 : 6 * N + 1 ≤ -S := by omega
    have h1 : (6 * N + 1) * (6 * N + 1) ≤ (-S) * (-S) :=
      Int.mul_le_mul hS6 hS6 (by omega) (by omega)
    have h2 : N * E ≤ N * 2318 := Int.mul_le_mul_of_nonneg_left he (by omega)
    have h3 : N * 2318 < N * (36 * N) := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h4 : (-S) * (-S) = S * S := by grind
    have h5 : N * (36 * N) < (6 * N + 1) * (6 * N + 1) := by grind
    omega

/-! ### The closure step -/

/-- The induction hypothesis, for vectors of norm below `n`. -/
def IHyp (n : Int) : Prop :=
  ∀ d : V4, d.norm2 < n → d ≠ ⟨0, 0, 0, 0⟩ → (d.sum = -1 ∨ d.sum = 0 ∨ d.sum = 1) →
    ∀ κ, κ < 64 → inFN (cls d).toNat κ = true → RealV d κ

theorem src_lt {o : Opt} {v : V4} {κ : Nat} (g : Good v κ o) : o.a * 16 + o.b * 4 + o.c < 64 := by
  have := g.ha; have := g.hb; have := g.hc; omega

theorem closure_step {v : V4} {κ : Nat} (hn : 65 ≤ v.norm2)
    (hexc : v.norm2 < 100 → excN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = false)
    (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) (hκ : κ < 64) (hF : inFN (cls v).toNat κ = true)
    (IH : IHyp v.norm2) : RealV v κ := by
  obtain ⟨hri3, hri1, hri2⟩ := riOf_of_sum hs
  obtain ⟨hcI, hclt⟩ := cls_toNat v
  have hdec := rho_decomp hri3
  obtain ⟨lo, hi, data, hlo, hhi, hch⟩ := clos_dispatch (riOf (cls v).toNat) ((cls v).toNat / 85) hri3 (by omega)
  obtain ⟨_, hspec⟩ := closChunk_spec hch
  obtain ⟨hrep, htgt⟩ := hspec _ hlo hhi
  rw [hdec] at htgt
  obtain ⟨rec, hrec⟩ := htgt κ hκ hF
  obtain ⟨hrc, hrs⟩ := repOK_spec hrep hri3
  rw [hdec] at hrc
  generalize hV0 : repN (riOf (cls v).toNat) ((cls v).toNat / 85) 0 = V0 at hrec hrc hrs
  generalize hV1 : repN (riOf (cls v).toNat) ((cls v).toNat / 85) 1 = V1 at hrec hrc hrs
  generalize hV2 : repN (riOf (cls v).toNat) ((cls v).toNat / 85) 2 = V2 at hrec hrc hrs
  generalize hV3 : repN (riOf (cls v).toNat) ((cls v).toNat / 85) 3 = V3 at hrec hrc hrs
  have b0 : V0 < 256 := hV0 ▸ repN_lt _ _ _
  have b1 : V1 < 256 := hV1 ▸ repN_lt _ _ _
  have b2 : V2 < 256 := hV2 ▸ repN_lt _ _ _
  have b3 : V3 < 256 := hV3 ▸ repN_lt _ _ _
  generalize hvr : vOf V0 V1 V2 V3 = vr at hrc hrs
  have hclsEq : cls vr = cls v := by rw [hrc, hcI]
  have hsumEq : vr.sum = v.sum := by
    rw [hrs]
    by_cases h1 : riOf (cls v).toNat = 1
    · rw [if_pos h1]; exact (hri1.mp h1).symm
    · rw [if_neg h1]
      by_cases h2 : riOf (cls v).toNat = 2
      · rw [if_pos h2]; exact (hri2.mp h2).symm
      · rw [if_neg h2]; have := mt hri1.mpr h1; have := mt hri2.mpr h2; omega
  -- the class shift between v and its representative
  have hct : cls (v.sub vr) = 0 := cls_sub_same hclsEq
  have hmt := pull_mul v vr hct
  have ht0 : (pull v vr).sum = 0 := by
    have h3 := mulM_sum (pull v vr); rw [hmt] at h3
    have h4 : (v.sub vr).sum = v.sum - vr.sum := by simp only [V4.sub, V4.sum]; omega
    omega
  have h85 := sum_zero_cls ht0
  obtain ⟨t0, t1⟩ := cls_range (pull v vr)
  have hk : (cls (pull v vr)).toNat / 85 < 511 := by omega
  have hk' : 85 * (((cls (pull v vr)).toNat / 85 : Nat) : Int) = cls (pull v vr) := by omega
  -- an option of the record covering this shift
  obtain ⟨L, hfin, hitems⟩ := targetOK_spec hrec
  obtain ⟨hok, hfull, halt⟩ := tfinal_spec hfin
  have hbit : (orAll (L.map (·.2.1))).testBit ((cls (pull v vr)).toNat / 85) = true := by
    rw [hfull]; exact testBit_FULL hk
  obtain ⟨m, hm, hmb⟩ := testBit_orAll hbit
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  obtain ⟨f, rfl⟩ := hitems x hx
  have hokP := hok _ hx
  have hal := halt _ hx
  simp only [item] at hokP hmb hal
  generalize hPdef : evalP V0 V1 V2 V3 κ (f % 2 ^ 27) = P at hokP hmb hal
  obtain ⟨g, hpull, hh, hsrc, he, hne, hne2, hrisky, -, -, -, -⟩ := evalP_spec b0 b1 b2 b3 (hPdef ▸ hokP)
  rw [hPdef] at hpull hh hsrc he hne hne2 hrisky
  rw [hvr] at hpull hh
  rw [hvr] at g
  generalize ho : optOf (f % 2 ^ 27) = o at g hpull hh hsrc he hne hrisky
  -- the option is good for v too
  have g' : Good v κ o :=
    { g with hsum := by rw [← hsumEq]; exact g.hsum, hcls := cls_sub_shift g.hcls hclsEq }
  have hp : pull v o.e = (pull vr o.e).add (pull v vr) := by
    apply mulM_inj
    rw [mulM_add, pull_mul v o.e g'.hcls, pull_mul vr o.e g.hcls, hmt, add_sub_split]
  have hclsd : cls (pull v o.e) = (cls (pull vr o.e) + cls (pull v vr)) % DD := by rw [hp, cls_add]
  -- the mask bit: the source context lies in F(class of pull v e)
  obtain ⟨hr3', -, -⟩ := riOf_of_sum (pull_sum g)
  obtain ⟨hpI, hplt⟩ := cls_toNat (pull vr o.e)
  have hhP : hP P = (cls (pull vr o.e)).toNat := by omega
  have hsrc64 : srcP P < 64 := by rw [hsrc]; exact src_lt g
  have hin := testBit_maskP (by omega) (by rw [hhP]; exact hr3') hsrc64 hk hmb
  have hin' : inFN (cls (pull v o.e)).toNat (o.a * 16 + o.b * 4 + o.c) = true := by
    rw [← hsrc]
    have : (cls (pull v o.e)).toNat = (hP P + 85 * ((cls (pull v vr)).toNat / 85)) % 43435 := by
      rw [hclsd]; simp only [DD]; omega
    rw [this]; exact hin
  by_cases hev : o.e = v
  · -- the degenerate case d = 0: v = e
    have hsv : v.sum = o.d2 := by rw [← hev]; exact e_sum g
    have hr1 : riskyP P = 1 := hrisky.mpr (by omega)
    have hnn : ((neP P : Nat) : Int) = v.norm2 := by rw [hne, hev]
    have hge : 65 ≤ neP P := by omega
    have hneed : needAlt P = true := by simp [needAlt, hr1, hge]
    have hw : vOf (eP P 0 + 64) (eP P 1 + 64) (eP P 2 + 64) (eP P 3 + 64) = v := by
      rw [← hev, he]; simp only [vOf, V4.mk.injEq]; omega
    have e0 : eP P 0 < 128 := Nat.mod_lt _ (by decide)
    have e1 : eP P 1 < 128 := Nat.mod_lt _ (by decide)
    have e2 : eP P 2 < 128 := Nat.mod_lt _ (by decide)
    have e3 : eP P 3 < 128 := Nat.mod_lt _ (by decide)
    rcases hal with h | ⟨_, hlift⟩ | ⟨_, hx2⟩
    · rw [hneed] at h; exact absurd h (by decide)
    · obtain ⟨g2, hz2, hlt2, hin2⟩ := liftOK_spec (by omega) (by omega) (by omega) (by omega) hlift
      rw [hw] at g2 hz2 hlt2 hin2
      exact step g2 (IH _ (by omega) hz2 (pull_sum g2) _ (src_lt g2) hin2)
    · exfalso
      obtain ⟨-, -, -, -, -, -, hn100⟩ := excN_spec (by omega) (by omega) (by omega) (by omega) hx2
      have hnI := norm2N_eq (eP P 0 + 64) (eP P 1 + 64) (eP P 2 + 64) (eP P 3 + 64)
      rw [hw] at hnI
      have hw2 : eP P 0 + 64 = wOf v.a ∧ eP P 1 + 64 = wOf v.b ∧ eP P 2 + 64 = wOf v.c ∧
          eP P 3 + 64 = wOf v.d := by
        rw [← hw]; simp only [wOf, vOf]; omega
      rw [hw2.1, hw2.2.1, hw2.2.2.1, hw2.2.2.2] at hx2
      rw [hexc (by omega)] at hx2
      exact absurd hx2 (by decide)
  · have hz : pull v o.e ≠ ⟨0, 0, 0, 0⟩ := fun hz => hev (pull_zero g' hz).1.symm
    have hlt := norm_decrease (pull_mul v o.e g'.hcls) hn (by omega)
    exact step g' (IH _ hlt hz (pull_sum g') _ (src_lt g') hin')

/-! ### The base step -/

theorem base_step {v : V4} {κ : Nat}
    (hb : v.norm2 < 65 ∨ (v.norm2 < 100 ∧ excN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = true))
    (hne : v ≠ ⟨0, 0, 0, 0⟩) (hs : v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) (hκ : κ < 64)
    (hF : inFN (cls v).toNat κ = true) (IH : IHyp v.norm2) : RealV v κ := by
  have h100 : v.norm2 < (9 + 1) * (9 + 1) := by omega
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := coords (v := v) (B := 9) (by omega) h100
  obtain ⟨hx, hy, hspec⟩ := baseChunk_spec (base_dispatch (v.a + 9).toNat (v.b + 9).toNat
    (by omega) (by omega)).choose_spec
  have hu : (v.c + 9).toNat * 3 + (v.sum + 1).toNat < 57 := by simp only [V4.sum] at hs ⊢; omega
  have hw0 : (v.a + 9).toNat + 119 = wOf v.a := by simp only [wOf]; omega
  have hw1 : (v.b + 9).toNat + 119 = wOf v.b := by simp only [wOf]; omega
  have hw2 : ((v.c + 9).toNat * 3 + (v.sum + 1).toNat) / 3 + 119 = wOf v.c := by
    simp only [wOf, V4.sum] at hs ⊢; omega
  have hw3 : ((v.c + 9).toNat * 3 + (v.sum + 1).toNat) % 3 + 511 - (wOf v.a) - (wOf v.b) - (wOf v.c)
      = wOf v.d := by simp only [wOf, V4.sum] at hs ⊢; omega
  have hs3 : ((v.c + 9).toNat * 3 + (v.sum + 1).toNat) % 3 = (v.sum + 1).toNat := by
    simp only [V4.sum] at hs ⊢; omega
  have hvw := vOf_wOf v (by omega) (by omega) (by omega) (by omega)
  have hnI := norm2N_eq (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d)
  have hcI := clsN_eq (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d)
  rw [hvw] at hnI hcI
  have hnz : v.norm2 ≠ 0 := fun h => hne (norm2_zero h)
  have hval : bvalid ((v.a + 9).toNat + 119) ((v.b + 9).toNat + 119)
      (((v.c + 9).toNat * 3 + (v.sum + 1).toNat) / 3 + 119) (((v.c + 9).toNat * 3 + (v.sum + 1).toNat) % 3)
      = true := by
    rw [hw0, hw1, hw2, hs3]
    have hw3' : (v.sum + 1).toNat + 511 - wOf v.a - wOf v.b - wOf v.c = wOf v.d := by
      rw [← hs3]; exact hw3
    simp only [bvalid, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hw3']
    refine ⟨⟨by simp only [wOf, V4.sum] at hs ⊢; omega, by omega⟩, ?_⟩
    rcases hb with h | ⟨_, h⟩
    · exact Or.inl (by omega)
    · exact Or.inr h
  have hFN : inFN (clsN ((v.a + 9).toNat + 119) ((v.b + 9).toNat + 119)
      (((v.c + 9).toNat * 3 + (v.sum + 1).toNat) / 3 + 119)
      (((v.c + 9).toNat * 3 + (v.sum + 1).toNat) % 3 + 511 - ((v.a + 9).toNat + 119) - ((v.b + 9).toNat + 119)
        - (((v.c + 9).toNat * 3 + (v.sum + 1).toNat) / 3 + 119))) κ = true := by
    rw [hw0, hw1, hw2, hw3]
    have : clsN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = (cls v).toNat := by
      have := cls_toNat v; omega
    rw [this]; exact hF
  obtain ⟨rec, hrec⟩ := hspec _ hu hval κ hκ hFN
  rw [hw0, hw1, hw2, hw3] at hrec
  rcases baseRecOK_spec hrec with ⟨desc, hl⟩ | hreal
  · obtain ⟨g, hz, hlt, hin⟩ := liftOK_spec (by simp only [wOf]; omega) (by simp only [wOf]; omega)
      (by simp only [wOf]; omega) (by simp only [wOf]; omega) hl
    rw [hvw] at g hz hlt hin
    exact step g (IH _ (by omega) hz (pull_sum g) _ (src_lt g) hin)
  · rw [hvw] at hreal; exact hreal

/-! ### The induction and Theorem 1 -/

theorem realised_k (n : Nat) : ∀ v : V4, v.norm2 = n → v ≠ ⟨0, 0, 0, 0⟩ →
    (v.sum = -1 ∨ v.sum = 0 ∨ v.sum = 1) → ∀ κ, κ < 64 → inFN (cls v).toNat κ = true → RealV v κ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro v hn hne hs κ hκ hF
  have IH : IHyp v.norm2 := by
    intro d hd hdne hds κ' hκ' hF'
    have := norm2_nonneg d
    exact ih d.norm2.toNat (by omega) d (by omega) hdne hds κ' hκ' hF'
  by_cases hb : v.norm2 < 65 ∨ (v.norm2 < 100 ∧ excN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = true)
  · exact base_step hb hne hs hκ hF IH
  · have h65 : 65 ≤ v.norm2 := by omega
    have hexc : v.norm2 < 100 → excN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d) = false := by
      intro h; cases hx : excN (wOf v.a) (wOf v.b) (wOf v.c) (wOf v.d)
      · rfl
      · exact absurd (Or.inr ⟨h, hx⟩) hb
    exact closure_step h65 hexc hs hκ hF IH

/-- **Theorem 1 (vector form).** -/
theorem every_differenceK (v : V4) (hs : v.sum = 0) (hne : v ≠ ⟨0, 0, 0, 0⟩) :
    ∃ i m : Nat, 0 < m ∧ dV i (i + m) (i + 2 * m) = v := by
  obtain ⟨h0, -, -⟩ := cls_mod85 v
  have h85 := h0 hs
  obtain ⟨-, hlt⟩ := cls_toNat v
  have hk := nonemptyOK_k
  simp only [nonemptyOK, List.all_eq_true, List.mem_range, List.any_eq_true] at hk
  obtain ⟨κ, hκ, hin⟩ := hk ((cls v).toNat / 85) (by omega)
  have e : 85 * ((cls v).toNat / 85) = (cls v).toNat := by omega
  rw [e] at hin
  have hr := realised_k v.norm2.toNat v (by have := norm2_nonneg v; omega) hne (by omega) κ
    hκ hin
  obtain ⟨i, j, k, hij, hjk, hd, _⟩ := hr
  have hsum := dV_sum i j k
  rw [hd, hs] at hsum
  refine ⟨i, j - i, by omega, ?_⟩
  have e1 : i + (j - i) = j := by omega
  have e2 : i + 2 * (j - i) = k := by omega
  rw [e1, e2]; exact hd

end KeranenAdditive.Kern
