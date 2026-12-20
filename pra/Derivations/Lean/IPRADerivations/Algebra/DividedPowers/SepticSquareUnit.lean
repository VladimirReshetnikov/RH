import IPRADerivations.Algebra.DividedPowers.SepticPrimeSquare
import IPRADerivations.Algebra.DividedPowers.MultipleOrigin
import IPRADerivations.Algebra.DividedPowers.FormalPointLead
import IPRADerivations.Algebra.DividedPowers.ScalarActionPrefix
import IPRADerivations.Algebra.FiniteSeries.SquareLeadingModel
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.SequencePrefixRules

/-! # The square of the leading coefficient from a polynomial model

For multiplication by `p` of a formal point, compare the two sides of
`x_p·Ψ(x)² = Φ(x)` through row `2p²`. The retained length `D + 1` and the
degree bound `d` of `Φ` may vary independently. When the multiplication
series vanishes below `p²`, its row `b` at `p²` satisfies `b² = 1`.
The calculation uses the cubic relation, the origin of the multiple and
the initial term of `x`. The prefix rule transfers the answer to length
`p² + 1`.

In the algebra of `septicLeading`, `septic_prime_square_at` supplies the
vanishing. The full model `squareModel` takes `D = 2p²` and `d = p²`. -/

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
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at same_through_of_eq)

section Rows

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the model through row `2p²` using coefficients of `Φ` through degree `d`. -/
abbrev squareRowsAtDegree (p F R a D d Φ Ψ e : PTm n) : Fm PTm n :=
  let N := succ D
  let u := coeffUnit p F R zero
  let U := cubicIteration p F R zero D a D
  let X := fstT (pointIteration p F R zero N a U (indeterminateJet p F R zero N) (pred p))
  (jetAct p F R zero (succ d) u Φ ≐ Φ) ⋏ (entry Φ (p * p) ≐ u) ⋏ (entry Ψ zero ≐ u) ⋏
    sameThrough (jetMul p F R zero N X (jetMul p F R zero N (evalJet p F R zero e N U Ψ) (evalJet p F R zero e N U Ψ)))
      (evalJet p F R zero d N U Φ) (p * p + p * p)

variable [ModularCoefficients]

/-- A model through row `2p²` suffices in any packet where the lower rows vanish. -/
theorem leading_square_of_rows_at_degree (p F W a D d Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hW : Γ ⊢[PRAAx] lt W (pw p F))
    (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (hmd : Γ ⊢[PRAAx] le (p * p) d)
    (hZ : Γ ⊢[PRAAx] jetVanish p F (succ D) (scalarAction p F W zero D a p) (p * p))
    (model : Γ ⊢[PRAAx] squareRowsAtDegree p F W a D d Φ Ψ e) :
    let u := coeffUnit p F W zero
    let b := entry (scalarAction p F W zero (p * p) a p) (p * p)
    Γ ⊢[PRAAx] coeffMul p F W zero u (coeffMul p F W zero b b) ≐ u := by
  intro u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let m := p * p
  let c : TableContext Γ := ⟨p,F,W,zero,D,h2,hF,hW⟩
  have hm1 : Γ ⊢[PRAAx] le one m := Common.one_le_mul _ _ pos pos
  have h2m : Γ ⊢[PRAAx] lt (m + m) (succ D) := Common.lt_succ_of_le hDm
  have hmD : Γ ⊢[PRAAx] le m D := le_trans (le_add_right m m) hDm
  have h2N : Γ ⊢[PRAAx] lt two (succ D) :=
    Common.lt_succ_of_le (le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hm1 hm1)) hDm)
  have predp : Γ ⊢[PRAAx] pred p ≐ succ (monus p two) :=
    (congrPred (prime_eq_succ_succ hp)).eqTrans (pred_succ _)
  have curve := (multiple_motion c a (pred p)).andE₁
  have ⟨fixX,X0⟩ := multiple_x_origin c a (monus p two)
  ipra_rw [predp.eqSymm] at fixX using [subst_jetAct,subst_coeffUnit,subst_pointIteration,
    subst_cubicIteration,subst_indeterminateJet]
  ipra_rw [predp.eqSymm] at X0 using [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_pointIteration,subst_cubicIteration,subst_indeterminateJet,subst_coeffZero]
  have lowU := cubic_iteration_order p F W zero D a D pos
  have leadU := formal_x_lead c a h2N
  dsimp only [squareRowsAtDegree] at model
  ipra_rcases model as ⟨fixed,top,constΨ,rows⟩
  have long := square_leading_of_rows_at p F W zero (succ D) (jetConst p F (succ D) a) _ _ _ Φ Ψ m e d
    h2 hF hW curve fixX X0 hZ hm1 h2m lowU leadU hmd fixed top constΨ rows
  have same := same_through_at (scalar_action_prefix c a p m hmD) (le_refl m)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ same.eqSymm same.eqSymm)).eqTrans long

#print axioms leading_square_of_rows_at_degree

end Rows

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Specialize to the algebra of `septicLeading`, where the lower rows vanish. -/
theorem septic_leading_square_at_degree (p D d Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (hmd : Γ ⊢[PRAAx] le (p * p) d)
    (model : Γ ⊢[PRAAx] squareRowsAtDegree p (num 4) (weightedRoot p (num 63) one)
      (basis p (num 4) one) D d Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u := by
  intro W u b
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let F : PTm n := num 4
  let m := p * p
  have hD : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hD
  have hmD : Γ ⊢[PRAAx] le m D := le_trans (le_add_right m m) hDm
  have hZ := septic_prime_square_at p D hp residue
    (le_trans (Common.one_le_mul p p pos pos) hmD) (le_trans hmD (le_succ_self D))
  exact leading_square_of_rows_at_degree p F W (basis p F one) D d Φ Ψ e hp hD hW hDm hmd hZ model

/-- The degree-`p²` model of multiplication by `p` in the `x`-coordinate, in the algebra of
`septicLeading` at length `2p² + 1`. -/
def squareModel (p Φ Ψ e : PTm n) : Fm PTm n :=
  let F : PTm n := num 4
  let R := weightedRoot p (num 63) one
  let d := p * p + p * p
  let N := succ d
  let a := basis p F one
  let u := coeffUnit p F R zero
  let U := cubicIteration p F R zero d a d
  let X := fstT (pointIteration p F R zero N a U (indeterminateJet p F R zero N) (pred p))
  (jetAct p F R zero (succ (p * p)) u Φ ≐ Φ) ⋏ (entry Φ (p * p) ≐ u) ⋏ (entry Ψ zero ≐ u) ⋏
    (jetMul p F R zero N X (jetMul p F R zero N (evalJet p F R zero e N U Ψ) (evalJet p F R zero e N U Ψ)) ≐
      evalJet p F R zero (p * p) N U Φ)

/-- `b² = 1` for the leading row of `septicLeading`, given the degree-`p²` model. -/
theorem septic_leading_square (p Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (model : Γ ⊢[PRAAx] squareModel p Φ Ψ e) :
    let W := weightedRoot p (num 63) one
    let u := coeffUnit p (num 4) W zero
    let b := entry (scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] coeffMul p (num 4) W zero u (coeffMul p (num 4) W zero b b) ≐ u := by
  intro W u b
  dsimp only [squareModel] at model
  ipra_rcases model as ⟨fixed,top,constΨ,identity⟩
  refine septic_leading_square_at_degree p (p*p + p*p) (p*p) Φ Ψ e hp residue (le_refl _) (le_refl _) ?_
  dsimp only [squareRowsAtDegree]
  exact .andI fixed (.andI top (.andI constΨ (same_through_of_eq identity _)))

#print axioms septic_leading_square_at_degree
#print axioms septic_leading_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
