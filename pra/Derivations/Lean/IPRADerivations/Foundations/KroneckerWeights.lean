import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.AlgebraTactics

/-! Substitution of each label by the monomial of degree p^J b^i.
The same common factor can be removed from a word or its histogram.
Reducing J by e gives the exact exponents for a Frobenius root. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Foundations.KroneckerEncoding

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (weightedCounts subst_weightedCounts substitutedExponent
  weightedLabels labelRange labelCounts weighted_label_counts labelPowerSum
  label_power_sum_as_substitution)
open private weightedCountsBody weighted_counts_body_at exponentBody exponent_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kroneckerWeight (p J b i : PTm n) := pw p J * pw b i

def kroneckerBody : PTm 2 := fstT (var 1) * pw (sndT (var 1)) (var 0)

def kroneckerExponent (p J b A N : PTm n) :=
  weightedCounts kroneckerBody A (pairT (pw p J) b) N

ipra_subst kroneckerWeight []
ipra_subst kroneckerExponent [subst_weightedCounts]

theorem kronecker_weight_at (p J b i : PTm n) :
    Γ ⊢[PRAAx] inst2 kroneckerBody i (pairT (pw p J) b) ≐ kroneckerWeight p J b i := by
  simp only [kroneckerBody,inst2,PTm.subst_mul,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (congrPw (snd_pair _ _) (.eqRefl _))

theorem kronecker_scale (p J b A N : PTm n) :
    Γ ⊢[PRAAx] kroneckerExponent p J b A N ≐ pw p J * substitutedExponent A b N := by
  apply sum_scale_bounded (weightedCountsBody kroneckerBody) exponentBody
  ipra_enter [_hi]
  ipra_rw [weighted_counts_body_at,kronecker_weight_at,exponent_body_at]
  unfold kroneckerWeight
  ipra_ring

theorem kronecker_word (p J b S q N : PTm n) (h : Γ ⊢[PRAAx] labelRange S q N) :
    Γ ⊢[PRAAx] weightedLabels kroneckerBody S (pairT (pw p J) b) q ≐
      pw p J * labelPowerSum S b q :=
  (weighted_label_counts kroneckerBody S b (pairT (pw p J) b) q N h).eqSymm.eqTrans
    ((kronecker_scale p J b _ N).eqTrans (congrMul (.eqRefl _)
      (label_power_sum_as_substitution S b q N h).eqSymm))

theorem kronecker_root (p J e b i : PTm n) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] pw p e * kroneckerWeight p (monus J e) b i ≐ kroneckerWeight p J b i :=
  (mul_assoc _ _ _).eqSymm.eqTrans
    (congrMul ((pw_add _ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) (eq_add_of_le he).eqSymm))
      (.eqRefl _))

theorem kronecker_exponent_root (p J e b A N : PTm n) (he : Γ ⊢[PRAAx] le e J) :
    Γ ⊢[PRAAx] pw p e * kroneckerExponent p (monus J e) b A N ≐
      kroneckerExponent p J b A N := by
  ipra_rw [kronecker_scale,kronecker_scale]
  exact (mul_assoc _ _ _).eqSymm.eqTrans
    (congrMul ((pw_add _ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) (eq_add_of_le he).eqSymm))
      (.eqRefl _))

#print axioms kronecker_weight_at
#print axioms kronecker_scale
#print axioms kronecker_word
#print axioms kronecker_root
#print axioms kronecker_exponent_root

end LeanProofs.IPRA.Foundations.KroneckerEncoding
