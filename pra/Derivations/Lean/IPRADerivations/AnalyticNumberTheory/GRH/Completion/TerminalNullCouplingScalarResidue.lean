import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetClear
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.InverseSearch

/-! Natural representatives of integral rational codes at any prime power.
Clear the denominator, then multiply back by its Bézout inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalGaussianEmbedding (embed embed_multiply embed_one embed_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarResidue (p k t : PTm n) :=
  rem (VectorJet.residue (pw p k) t * PowerResidue.inv (denominatorOf t) (pw p k)) (pw p k)

@[simp] theorem subst_scalarResidue {m : ℕ} (σ : Fin n → PTm m) (p k t : PTm n) :
    Syn.subst σ (scalarResidue p k t) = scalarResidue (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ t) := by
  simp only [scalarResidue,rem,pw,subst_ap2,PTm.subst_mul,VectorJet.subst_residue,
    GRH.subst_inv,subst_denominatorOf]

theorem scalar_residue_lt (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (scalarResidue p k t) (pw p k) :=
  rem_lt _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)

private theorem denominator_inverse (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integral p t) : Γ ⊢[PRAAx]
    rem (denominatorOf t * PowerResidue.inv (denominatorOf t) (pw p k)) (pw p k) ≐ rem one (pw p k) := by
  have pos := Common.pos_of_one_le (RationalNormalForm.denominator_positive (Γ := Γ) t)
  have cop := Totient.coprime_pow pos (gcd_comm_one pos (gcd_prime hp ht)) k
  ipra_cases (zero_or_succ k) as [hz,hs] with [hp,cop]
  · have q := (congrAp2 powF hz (.eqRefl p)).eqTrans (pw_zero p)
    exact (congrAp2 remF (.eqRefl _) q).eqTrans ((Euler.rem_one _).eqTrans
      ((Euler.rem_one _).eqSymm.eqTrans (congrAp2 remF (.eqRefl _) q.eqSymm)))
  exact PowerResidue.inv_spec (le_trans hp.andE₁ (le_base_pw (Common.one_le_of_pos hs))) cop

theorem scalar_residue (p k t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] integral p t) :
    Γ ⊢[PRAAx] agreesAt p k t (natCode (scalarResidue p k t)) := by
  let D := denominatorOf t
  let u := PowerResidue.inv D (pw p k)
  have clear : Γ ⊢[PRAAx] agreesAt p k (multiply t (natCode D))
      (natCode (VectorJet.residue (pw p k) t)) :=
    agree_congr ((VectorJet.remove_denominator t).eqSymm.eqTrans (multiply_commutative _ _))
      (.eqRefl _) (VectorJet.reverse_agreement hp (basis_agreement p k (fstT t) hp))
  have back := agree_congr ((multiply_associative _ _ _).eqTrans
      (multiply_congr (.eqRefl _) (natCode_multiply _ _))) (.eqRefl _)
      (VectorJet.multiply_natural u hp clear)
  have eq := agree_integral_factor hp ht
    (natural_agreement hp (denominator_inverse p k t hp ht).eqSymm)
  have unit : Γ ⊢[PRAAx] embed (multiply t (natCode one)) ≐ embed t :=
    (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) embed_one).eqTrans
      (qmul_one_right _ (embed_canonical _)))
  exact agree_chain hp (agrees_of_q_embed (q_agree_congr unit (.eqRefl _)
    (q_agree_embed hp (agree_chain hp eq back))))
    (VectorJet.reverse_agreement hp (agree_remainder _ _ _ hp))

#print axioms subst_scalarResidue
#print axioms scalar_residue_lt
#print axioms scalar_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
