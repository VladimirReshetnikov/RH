import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeEquation

/-! Read the signed factors in the actual matrix actions. In particular,
the Gram charge includes both copies of the selected rank, while each
cofactor has scale one. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open Primes (prime)
open RationalGaussianEmbedding (embed embed_one)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same lift mul trans symm compose refl subst_same subst_mul)
open TerminalIndexedRelation (factor)
open TerminalIndexSplit (scaleMatrix gainFactor)
open TerminalLocalDirections (ratio_one)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_signed (p a b j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] power (ratio p a b) j ≐ ratio p (j*a) (j*b) := by
  ipra_induct_upto j (by trivial) using [subst_power]
  · refine (power_zero _).eqTrans ?_
    ipra_rw [zero_mul a,zero_mul b]
    exact (ratio_one _).eqSymm
  · ipra_step [ih,_hi] with [hp] using [Fermat.subst_prime,subst_power]
    refine (power_succ _ _).eqTrans ((RationalAlgebra.multiply_congr ih (.eqRefl _)).eqTrans
      ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
    ipra_rw [succ_mul (var 0 : PTm (n+1)) (Syn.shift a),succ_mul (var 0 : PTm (n+1)) (Syn.shift b)]

def gainPos (s : SourceData) (r : PTm 1) (p x : PTm n) :=
  (scalarAt r x + scalarAt r x) * (s.rounded.val p x).neg

def gainNeg (s : SourceData) (r : PTm 1) (p x : PTm n) :=
  (scalarAt r x + scalarAt r x) * (s.rounded.val p x).pos

theorem gain_at (s : SourceData) (r : PTm 1) (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gainFactor s r p x ≐ ratio p (gainPos s r p x) (gainNeg s r p x) :=
  ratio_signed p (s.rounded.val p x).neg (s.rounded.val p x).pos _ hp

private theorem factored (p F G m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (factor p F G m one a b) (gain F G (ratio p a b) m) m := by
  have e := TerminalIndexedAction.advance F G m (ratio p a b) zero hm len hf
  have t := compose (TerminalIndexedAction.start F G m (ratio p a b) hm)
    (refl (action F G m) m)
  exact trans e t

theorem charged (p F G c m a b : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hc : Γ ⊢[PRAAx] c ≐ ratio p a b) :
    Γ ⊢[PRAAx] generated p F G (scaled F G c m) m a b := by
  ipra_rw [hc] using [subst_generated,subst_scaled]
  have q := scaled_read F G (ratio p a b) m hm hf hg
  have t := factored p F G m a b hm len hf
  exact TerminalIndexedMatrix.trans q (symm t)

private theorem left_once (A m : PTm n) :
    Γ ⊢[PRAAx] same (mul (diagonal qone m m) (lift A m) m) (lift A m) m := by
  have t := TerminalIndexedScale.commute (Γ := Γ) qone (lift A m) m
  have e := compose (refl (lift A m) m) (TerminalLatticeMap.unit_matrix (Γ := Γ) m)
  have d := TerminalLatticeNeutral.right (Γ := Γ) A m
  have g := TerminalIndexedMatrix.trans t (symm e)
  exact TerminalIndexedMatrix.trans g d

theorem uncharged (p F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] generated p F G (multiplicationMatrix F G m) m zero zero := by
  let B := multiplicationMatrix F G m
  have e : Γ ⊢[PRAAx] same (lift B m) (action F G m) m := TerminalInverseColumn.represented _ _ _ hm hf hg
  have z := compose (refl (scaleMatrix (ratio p zero zero) m) m) (symm e)
  have t := trans (factored p F G m zero zero hm len hf) z
  unfold scaleMatrix at t
  ipra_rw [ratio_one p,embed_one] at t using [subst_same,subst_mul,subst_diagonal]
  exact symm (TerminalIndexedMatrix.trans t (left_once B m))

#print axioms gain_at
#print axioms charged
#print axioms uncharged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
