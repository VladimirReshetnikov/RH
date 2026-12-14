import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Scaling the exponential coefficient from its exact denominator valuation
to any larger degree commutes with taking residues at arbitrary precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (subst_normalize)
open TerminalJetExponential (divisor divisor_positive divisor_value factorialCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem balance (p v d m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p d m) (natCode (pw p v)) ≐
      multiply (natCode (pw p d)) (expRatio p v m) := by
  have hd := divisor_positive p m hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans
    (Prf.eqTrans ?_ (scale_fraction _ _ _ hd)))
  have eq : Γ ⊢[PRAAx] pw p v * (pw p d * one) ≐ pw p d * (pw p v * one) := by ipra_ring
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem correction_scale (p k d m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (factorialCost p m) d) :
    let v := factorialCost p m
    Γ ⊢[PRAAx] rem (scalarResidue p k (expRatio p d m) * pw p v) (pw p k) ≐
      rem (pw p d * scalarResidue p k (expRatio p v m)) (pw p k) := by
  intro v
  have hd := divisor_positive p m hp
  have paid := le_congr (divisor_value p m hp).eqSymm (.eqRefl _) (le_refl v)
  have left := VectorJet.multiply_natural (pw p v) hp
    (scalar_residue p k (expRatio p d m) hp
      (graded_fraction_integral p _ d one hp hd (le_trans paid h)))
  have right := agree_integral_factor hp (VectorJet.nat_integral p (pw p d) hp)
    (scalar_residue p k (expRatio p v m) hp (graded_fraction_integral p _ v one hp hd paid))
  exact SourceEvaluation.residues hp (q_agree_embed hp (agree_chain hp
    (VectorJet.reverse_agreement hp (agree_congr (balance p v d m hp) (.eqRefl _) left))
    (agree_congr (.eqRefl _) (natCode_multiply _ _) right)))

#print axioms correction_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
