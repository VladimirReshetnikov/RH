import IPRADerivations.Algebra.DividedPowers.SepticPrimeSquare
import IPRADerivations.Algebra.DividedPowers.MultipleOrigin
import IPRADerivations.Algebra.DividedPowers.FormalPointLead
import IPRADerivations.Algebra.DividedPowers.ScalarActionPrefix
import IPRADerivations.Algebra.DividedPowers.SepticSquareUnit
import IPRADerivations.Algebra.FiniteSeries.SquareLeadingRows

/-! # `b² = 1` from the degree-`p²` model at any length

`septic_leading_square_rows` is `septic_leading_square` at length `D + 1` for any
`D ≥ 2p²`, with the model required only in the rows up to `2p²`
(`squareRowsModel`, `square_leading_of_rows`). The Kummer ladder provides the
model at a longer length, up to a jet killed by a power of `T`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt septicSquareClass)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-`p²` model at length `D + 1`, required only in the rows up to `2p²`. -/
def squareRowsModel (p D Φ Ψ e : PTm n) : Fm PTm n :=
  let F : PTm n := num 4
  let R := weightedRoot p (num 63) one
  let N := succ D
  let a := basis p F one
  let u := coeffUnit p F R zero
  let U := cubicIteration p F R zero D a D
  let X := fstT (pointIteration p F R zero N a U (indeterminateJet p F R zero N) (pred p))
  (jetAct p F R zero (succ (p * p)) u Φ ≐ Φ) ⋏ (entry Φ (p * p) ≐ u) ⋏ (entry Ψ zero ≐ u) ⋏
    sameThrough (jetMul p F R zero N X (jetMul p F R zero N (evalJet p F R zero e N U Ψ) (evalJet p F R zero e N U Ψ)))
      (evalJet p F R zero (p * p) N U Φ) (p * p + p * p)

/-- `squareRowsModel` with `Φ` at length `D + 1`, evaluated with degree bound `D`. -/
def squareRowsModelAt (p D Φ Ψ e : PTm n) : Fm PTm n :=
  let F : PTm n := num 4
  let R := weightedRoot p (num 63) one
  let N := succ D
  let a := basis p F one
  let u := coeffUnit p F R zero
  let U := cubicIteration p F R zero D a D
  let X := fstT (pointIteration p F R zero N a U (indeterminateJet p F R zero N) (pred p))
  (jetAct p F R zero (succ D) u Φ ≐ Φ) ⋏ (entry Φ (p * p) ≐ u) ⋏ (entry Ψ zero ≐ u) ⋏
    sameThrough (jetMul p F R zero N X (jetMul p F R zero N (evalJet p F R zero e N U Ψ) (evalJet p F R zero e N U Ψ)))
      (evalJet p F R zero D N U Φ) (p * p + p * p)

/-- `b² = 1` for the leading row of `septicLeading`, given the degree-`p²` model in the rows up to `2p²`. -/
theorem septic_leading_square_rows (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModel p D Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u := by
  intro W u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let F : PTm n := num 4
  let m := p * p
  let d := D
  have hD : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hD
  let c : TableContext Γ := ⟨p,F,W,zero,d,h2,hD,hW⟩
  let a := basis p F one
  have hm1 : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _ pos pos
  have hd : Γ ⊢[PRAAx] le one d := le_trans (le_trans hm1 (le_add_right m m)) hDm
  have h2m : Γ ⊢[PRAAx] lt (m + m) (succ d) := Common.lt_succ_of_le hDm
  have hmd : Γ ⊢[PRAAx] le m d := le_trans (le_add_right m m) hDm
  have h2N : Γ ⊢[PRAAx] lt two (succ d) :=
    Common.lt_succ_of_le (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hm1 hm1)) hDm)
  -- the index of `[p]` and of `[succ (monus p 2)]`
  have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have curve := (multiple_motion c a (pred p)).andE₁
  have ox := multiple_x_origin c a (monus p two)
  dsimp only at ox
  have fixX := ox.1
  have X0 := ox.2
  ipra_rw [predp.eqSymm] at fixX using [subst_jetAct,subst_coeffUnit,subst_pointIteration,
    subst_cubicIteration,subst_indeterminateJet]
  ipra_rw [predp.eqSymm] at X0 using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_pointIteration,subst_cubicIteration,subst_indeterminateJet,subst_coeffZero]
  have hZ := septic_prime_square_at p d hp residue hd (le_trans hmd (le_succ_self d))
  have lowU := cubic_iteration_order p F W zero d a d pos
  have leadU := formal_x_lead c a h2N
  unfold squareRowsModel at model
  have long := square_leading_of_rows p F W zero (succ d) (jetConst p F (succ d) a) _ _ _ Φ Ψ m e
    h2 hD hW curve fixX X0 hZ hm1 h2m lowU leadU model.andE₁ model.andE₂.andE₁ model.andE₂.andE₂.andE₁
    model.andE₂.andE₂.andE₂
  have same := same_through_at (scalar_action_prefix c a p m hmd) (le_refl m)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ same.eqSymm same.eqSymm)).eqTrans long

/-- `b² = 1` for the leading row of `septicLeading`, given the model with `Φ` at length `D + 1`. -/
theorem septic_leading_square_rows_at (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModelAt p D Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u := by
  intro W u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let F : PTm n := num 4
  let m := p * p
  let d := D
  have hD : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hD
  let c : TableContext Γ := ⟨p,F,W,zero,d,h2,hD,hW⟩
  let a := basis p F one
  have hm1 : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _ pos pos
  have hd : Γ ⊢[PRAAx] le one d := le_trans (le_trans hm1 (le_add_right m m)) hDm
  have h2m : Γ ⊢[PRAAx] lt (m + m) (succ d) := Common.lt_succ_of_le hDm
  have hmd : Γ ⊢[PRAAx] le m d := le_trans (le_add_right m m) hDm
  have h2N : Γ ⊢[PRAAx] lt two (succ d) :=
    Common.lt_succ_of_le (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hm1 hm1)) hDm)
  -- the index of `[p]` and of `[succ (monus p 2)]`
  have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have curve := (multiple_motion c a (pred p)).andE₁
  have ox := multiple_x_origin c a (monus p two)
  dsimp only at ox
  have fixX := ox.1
  have X0 := ox.2
  ipra_rw [predp.eqSymm] at fixX using [subst_jetAct,subst_coeffUnit,subst_pointIteration,
    subst_cubicIteration,subst_indeterminateJet]
  ipra_rw [predp.eqSymm] at X0 using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_pointIteration,subst_cubicIteration,subst_indeterminateJet,subst_coeffZero]
  have hZ := septic_prime_square_at p d hp residue hd (le_trans hmd (le_succ_self d))
  have lowU := cubic_iteration_order p F W zero d a d pos
  have leadU := formal_x_lead c a h2N
  unfold squareRowsModelAt at model
  have long := square_leading_of_rows_at p F W zero (succ d) (jetConst p F (succ d) a) _ _ _ Φ Ψ m e d
    h2 hD hW curve fixX X0 hZ hm1 h2m lowU leadU hmd model.andE₁ model.andE₂.andE₁ model.andE₂.andE₂.andE₁
    model.andE₂.andE₂.andE₂
  have same := same_through_at (scalar_action_prefix c a p m hmd) (le_refl m)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ same.eqSymm same.eqSymm)).eqTrans long

#print axioms septic_leading_square_rows
#print axioms septic_leading_square_rows_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
