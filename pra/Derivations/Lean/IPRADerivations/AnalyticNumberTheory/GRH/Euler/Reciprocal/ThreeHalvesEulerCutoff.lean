import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerRawHeadTransfer
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! A fixed dyadic shell suffices everywhere on Re(s)≥3/2 for the finite
Euler inverse. Its prefix is 2^256; the principal precision requirement is
at most 526 bits. All size comparisons are object-language derivations. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeHalvesEulerCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open GaussianDyadicRowTail (cutoff)
open GaussianDyadicPrefixBounds (cap)
open GaussianDyadicHyperbolaTail (threshold split highScale lowScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def X : PTm n := cutoff two (num 128)

theorem cutoff_value : Γ ⊢[PRAAx] (X : PTm n) ≐ unit (num 256) :=
  congrAp2 powF (by ipra_ring) (.eqRefl two)

private theorem length_le (z k : PTm n) (h : Γ ⊢[PRAAx] le z (unit k)) :
    Γ ⊢[PRAAx] le (binaryLength z) k :=
  GaussianRootScheduleOrder.binary_length_le_of_le_pow z k h

private theorem unit_product (i j k : PTm n) (hk : Γ ⊢[PRAAx] i+j ≐ k) :
    Γ ⊢[PRAAx] unit i*unit j ≐ unit k :=
  (pw_add two i j).eqSymm.eqTrans (congrAp2 powF hk (.eqRefl two))

private theorem cap_value : Γ ⊢[PRAAx] cap (two : PTm n) two ≐ num 18 :=
  (congrAdd (.eqRefl two) (congrMul (.eqRefl two) (congrMul (.eqRefl two) (pw_numeral 2 2)))).eqTrans (by ipra_ring)

theorem covers_rectangle : Γ ⊢[PRAAx] le (threshold two two two) (X : PTm n) := by
  let h := highScale (two : PTm n) two two
  let Y := split (two : PTm n) two two
  let k := lowScale (two : PTm n) two two
  have hi : Γ ⊢[PRAAx] le h (num 16) := by
    apply length_le
    have z := congrMul (.eqRefl (num 32)) (congrMul (.eqRefl two)
      (congrMul (congrMul (.eqRefl two) (congrMul (.eqRefl two) (cap_value (Γ := Γ)))) (pw_numeral 2 2)))
    exact le_congr z.eqSymm (pw_numeral 2 16).eqSymm (le_of_eq_add (d := num 47104) (by ipra_ring))
  have ys : Γ ⊢[PRAAx] le Y (unit (num 32)) := unit_monotone
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right two hi))
  have factor : Γ ⊢[PRAAx] two*(num 4*(two*unit two)) ≐ (num 64 : PTm n) :=
    (congrMul (.eqRefl two) (congrMul (.eqRefl _) (congrMul (.eqRefl two) (pw_numeral 2 2)))).eqTrans (by ipra_ring)
  have yi : Γ ⊢[PRAAx] num 32*(Y*(two*(num 4*(two*unit two)))) ≐ Y*unit (num 11) :=
    (congrMul (.eqRefl _) (congrMul (.eqRefl Y) factor)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] num 32*(Y*num 64) ≐ Y*num 2048).eqTrans
        (congrMul (.eqRefl Y) (pw_numeral 2 11).eqSymm))
  have lo : Γ ⊢[PRAAx] le k (num 43) := length_le _ _ (le_congr yi.eqSymm
    (unit_product (num 32) (num 11) (num 43) (by ipra_ring)) (mul_le_mul_right (unit (num 11)) ys))
  have zs : Γ ⊢[PRAAx] le (cutoff two k) (unit (num 86)) := unit_monotone
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right two lo))
  have product := AnalyticNumberTheory.PhiLower.le_mul_mono ys zs
  exact le_trans (le_congr (.eqRefl _) (unit_product (num 32) (num 86) (num 118) (by ipra_ring)) product)
    (le_congr (.eqRefl _) cutoff_value.eqSymm (unit_monotone (le_of_eq_add (d := num 138) (by ipra_ring))))

theorem principal_precision : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision (X : PTm n) (num 8)) (num 526) := by
  let x : PTm n := X
  have pos : Γ ⊢[PRAAx] le one x := unit_positive _
  have twice : Γ ⊢[PRAAx] le (succ x) (two*x) := by ipra_le sl pos
  have cost : Γ ⊢[PRAAx] le (num 8*PrincipalMobiusCutoffInverse.cost x) (num 16384*(x*x)) := by
    have h := mul_le_mul_left (num 8*x*num 632) twice
    change Γ ⊢[PRAAx] le (num 8*(x*(succ x*num 632))) (num 16384*(x*x))
    ipra_le sl h+6272*sl (zero_le (x*x))
  have square := (congrMul (cutoff_value (Γ := Γ)) cutoff_value).eqTrans
    (unit_product _ _ (num 512) (by ipra_ring))
  have e := (congrMul (pw_numeral 2 14 (Γ := Γ)).eqSymm square).eqTrans
    (unit_product _ _ (num 526) (by ipra_ring))
  exact length_le _ _ (le_congr (.eqRefl _) e cost)

theorem root_budget : Γ ⊢[PRAAx] le (((X : PTm n)*num 3)*num 1024) (unit (num 268)) := by
  have bound : Γ ⊢[PRAAx] le ((X*num 3)*num 1024) (X*num 4096) := by
    ipra_le 1024*sl (zero_le (X : PTm n))
  exact le_congr (.eqRefl _) ((congrMul cutoff_value (pw_numeral 2 12).eqSymm).eqTrans
    (unit_product _ _ (num 268) (by ipra_ring))) bound

theorem tail_budget : Γ ⊢[PRAAx] le (num 16384 : PTm n) (unit (num 128)) :=
  le_congr (pw_numeral 2 14) (.eqRefl _)
    (unit_monotone (le_of_eq_add (d := num 114) (by ipra_ring)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeHalvesEulerCutoff
