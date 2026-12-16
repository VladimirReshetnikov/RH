import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixOpen
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentProduct
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentWindow

/-! # The first pairing detects failure at width one -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (openRow nonsingular subst_nonsingular dot dot_basis subst_dot digit blockImage
  subst_blockImage matVec_lt matrixMask openRow_of_mask scaled dot_scaled_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B : PTm 2} {q d v s j M z ρ t a : PTm n}

theorem first_pair (hq : Γ ⊢[PRAAx] le two q) (hv : Γ ⊢[PRAAx] lt v (pw q one)) :
    Γ ⊢[PRAAx] rem (dot q one one v) q ≐ v := by
  have low := (Division.div_mod_of_lt (Common.pos_of_two_le hq)
    (lt_congr (.eqRefl _) (Common.pw_one _) hv)).andE₂
  have first := dot_basis v hq (le_refl one : Γ ⊢[PRAAx] lt zero one)
  have div : Γ ⊢[PRAAx] quo v one ≐ v :=
    (div_mod_unique_at (.eqRefl (succ zero)) (q := v) (x := v) (r := zero)
      (by ipra_ring) (le_refl one)).andE₁
  ipra_rw [pw_zero] at first using [subst_dot,ResiduePivot.subst_digit]
  ipra_rw [first] using [ResiduePivot.subst_digit]
  unfold digit
  ipra_rw [pw_zero,div,low,low]

theorem first_image (A B : PTm 2) (s j M z t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) :
    let u := space q d z
    Γ ⊢[PRAAx] blockImage (rows (productRows A B)) q one s
      (atPlace j M (state q d M u) t) one ≐ value A B q d zero s j u one one := by
  intro u
  have pos := le_trans Common.one_le_two hq
  have bound : Γ ⊢[PRAAx] lt one (pw q one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hq
  exact (first_pair hq (matVec_lt _ _ _ _ pos)).eqSymm.eqTrans
    (product_leading A B s j M z t pos hd bound bound).eqSymm

theorem closed_of_first_zero (hp : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one d)
    (hρ : Γ ⊢[PRAAx] le one ρ)
    (e : Γ ⊢[PRAAx] value A B q d zero s j (space q d z) one one ≐ zero) (M t : PTm n) :
    Γ ⊢[PRAAx] inst2 (remainder (matrixMask (rows (productRows A B)) readField readCount)) s
      (atPlace j M (state q d M (space q d z)) (window q ρ t)) ≐ zero := by
  let u := state q d M (space q d z)
  let w := atPlace j M u (window q ρ t)
  let R := rows (productRows A B)
  have first := (first_image A B s j M z (window q ρ t) hp.andE₁ hd).eqTrans e
  have bound : Γ ⊢[PRAAx] lt one (pw q one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hp.andE₁
  let b := inst2 (remainder (matrixMask R readField readCount)) s w
  refine .orE (eq_or_ne b zero) .hyp0 ?_
  have op := openRow_of_mask (R := R) (s := s) hp.wk (readCount_at j M u q ρ t)
    (readField_at j M u q ρ t) Prf.hyp0
  have h : neg (b ≐ zero) :: Γ ⊢[PRAAx] nonsingular R q one s w := by
    ipra_elim op at one with [Order.lt_succ_of_le hρ.wk] using [openRow,subst_nonsingular]
  have wrong : neg (b ≐ zero) :: Γ ⊢[PRAAx] (one : PTm n) ≐ zero := by
    ipra_elim h at one with [bound.wk,first.wk] using [nonsingular,subst_blockImage]
  exact .botE _ (succ_ne_zero wrong)

theorem first_zero_of_scalar (hq : Γ ⊢[PRAAx] le one q)
    (iso : Γ ⊢[PRAAx] value A B q d zero zero j z one one ≐ zero)
    (line : Γ ⊢[PRAAx] valAt B q d s j z one ≐ scaled q d (valAt B q d zero j z one) a) :
    Γ ⊢[PRAAx] value A B q d zero s j z one one ≐ zero := by
  unfold value at *
  ipra_rw [line,dot_scaled_right _ _ _ _ hq,iso,mul_zero,rem_zero] using [subst_dot]

#print axioms closed_of_first_zero
#print axioms first_zero_of_scalar
#print axioms first_pair
#print axioms first_image

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
