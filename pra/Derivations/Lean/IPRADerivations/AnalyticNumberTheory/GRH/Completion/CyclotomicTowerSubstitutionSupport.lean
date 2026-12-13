import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionMonic
import IPRADerivations.Core.OrderTactics

/-! If a monic polynomial of degree rf divides F(X^r), for monic F
of degree f, its coefficients are those of F at multiples of r and
vanish everywhere else. All comparisons use canonical Gaussian values. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qzero qmul)
open GaussianRationalSyntheticDivision (qone qzero_canonical)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factors (W S C : PTm n) : Fm PTm n :=
  .all (evaluate (Syn.shift S) (var 0) ≐
    qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))

ipra_subst factors [Syn.subst_shift, Syn.shift_subst]

variable (W F C r f c : PTm n)
  (hW : Γ ⊢[PRAAx] length W ≐ succ (r*f)) (leadW : Γ ⊢[PRAAx] entry W zero ≐ qone)
  (hF : Γ ⊢[PRAAx] length F ≐ succ f) (leadF : Γ ⊢[PRAAx] entry F zero ≐ qone)
  (hr : Γ ⊢[PRAAx] le one r) (hC : Γ ⊢[PRAAx] length C ≐ succ c)
  (factor : Γ ⊢[PRAAx] factors W (compose F r) C)

include hW leadW hF leadF hr hC factor

theorem factor_entry (i : PTm n) (hi : Γ ⊢[PRAAx] le i (r*f)) :
    Γ ⊢[PRAAx] recode (entry W i) ≐ recode (entry (compose F r) i) :=
  monic_entry W (compose F r) C (r*f) c i hW leadW
    ((compose_length F r f hF).eqTrans (congrSucc (mul_comm _ _)))
    ((compose_leading F r f hF hr).eqTrans leadF) hC factor hi

theorem factor_multiple (k : PTm n) (hk : Γ ⊢[PRAAx] le k f) :
    Γ ⊢[PRAAx] recode (entry W (k*r)) ≐ recode (entry F k) :=
  (factor_entry W F C r f c hW leadW hF leadF hr hC factor (k*r)
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_right r hk))).eqTrans
    (recode_congr (compose_multiple F r f k hF hr hk))

theorem factor_zero (i : PTm n) (hi : Γ ⊢[PRAAx] le i (r*f))
    (off : Γ ⊢[PRAAx] neg (rem i r ≐ zero)) :
    Γ ⊢[PRAAx] recode (entry W i) ≐ qzero := by
  have h := lt_congr (.eqRefl _) (span_succ F r f hF).eqSymm
    (Common.lt_succ_of_le (le_congr (.eqRefl _) (mul_comm _ _) hi))
  exact (factor_entry W F C r f c hW leadW hF leadF hr hC factor i hi).eqTrans
    ((recode_congr (compose_zero _ _ _ h (OrderTactics.one_le_of_ne_zero off))).eqTrans
      (recode_eq _ qzero_canonical))

#print axioms factor_entry
#print axioms factor_multiple
#print axioms factor_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
