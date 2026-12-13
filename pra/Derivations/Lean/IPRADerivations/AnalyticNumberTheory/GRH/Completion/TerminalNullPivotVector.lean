import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotMinor

/-! The sparse coefficient vector stores the signed polynomial coefficient at the multiples of the spacing and zero elsewhere. The determinant identity is an equality of vector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminant (wordCode)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open TerminalFillingPolynomialMinor
  (termAddress term_address_bound signedWordsAtDegree polynomialMinor
    horizon subst_horizon horizon_covers computed_minor_coefficient_at_degree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalLowCoefficientConvolution (subst_exponentCoefficient)
open TerminalFillingPolynomialMinor (subst_polynomialMinor)
open TerminalBorderingCofactorCoefficient (subst_retainedLabelRange)
open HeckeColengthPackedMinor (width)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def spacedCoefficient (q W C d l : PTm n) :=
  eqb (rem l W) zero * rem (integerLift q (exponentCoefficient C d (quo l W))) q
ipra_subst spacedCoefficient

def spacedBody : PTm 2 :=
  let p := fstT (var 1)
  let r := sndT (var 1)
  spacedCoefficient (fstT p) (sndT p) (fstT r) (sndT r) (var 0)

def polynomialVector (q F W C d : PTm n) :=
  sequence spacedBody F (pairT (pairT q W) (pairT C d))
ipra_subst polynomialVector

theorem polynomial_vector_at (q F W C d l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (polynomialVector q F W C d) l ≐ spacedCoefficient q W C d l := by
  refine (sequence_decode spacedBody hl).eqTrans ?_
  ipra_eval [spacedBody,subst_spacedCoefficient]

theorem determinant_vector_at (p F S H J E T m N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let b := succ T
    let L := horizon E b m
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J b E m) m) l ≐
      spacedCoefficient (pw p (succ H)) (pw p J) (polynomialMinor E b m L) (m*L) l := by
  intro b L
  unfold spacedCoefficient
  ipra_cases (eq_or_ne (rem l (pw p J)) zero) as [hit,miss] with [hp,hF,hm,labels,hl]
  · have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
    have eq := (div_mod_at (x := l) (Common.pos_of_one_le pos)).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
    refine (entry_congr (.eqRefl _) eq).eqTrans ?_
    exact (lifted_minor p F S H J E T m N _ hp hF hm labels
      (lt_congr eq (.eqRefl _) hl)).eqTrans
        ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (monomial_det_missed p F S H J E T m N l hp hF hm labels hl miss).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne miss)).eqSymm

theorem determinant_vector (p F S H J E T m N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N) :
    let b := succ T
    let L := horizon E b m
    Γ ⊢[PRAAx] liftDet p F S H (monomialMatrix p F J b E m) m ≐
      polynomialVector (pw p (succ H)) F (pw p J) (polynomialMinor E b m L) (m*L) := by
  intro b L
  have dim := (lift_fields (Γ := Γ) p F S H).andE₂
  let P := liftPacket p F S H
  let V := polynomialVector (pw p (succ H)) (width P) (pw p J) (polynomialMinor E b m L) (m*L)
  refine .eqTrans (packed_vectors_eq_of_entries (width P) _ V ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_) ?_
  · dsimp only [V,b,L,P]
    ipra_enter [hl] with [hp,hF,hm,labels,dim] using [Fermat.subst_prime,subst_liftPacket,width,
      subst_liftDet,subst_monomialMatrix,subst_polynomialVector,subst_horizon,subst_polynomialMinor,
      subst_retainedLabelRange]
    exact (determinant_vector_at _ _ _ _ _ _ _ _ _ _ hp hF hm labels
      (lt_congr (.eqRefl _) dim hl)).eqTrans (polynomial_vector_at _ _ _ _ _ _ hl).eqSymm
  · dsimp only [V,P]
    ipra_rw [dim] using [subst_polynomialVector]

#print axioms polynomial_vector_at
#print axioms determinant_vector_at
#print axioms determinant_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
