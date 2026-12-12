import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerScalars
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Core.RewriteTactics

/-! Gaussian-rational codes with denominator one in each component are
closed under the exact arithmetic used by monic reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumGaussianIntegral

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicRowsIntegerScalars (integer_add integer_negative integer_multiply integer_zero integer_one denominator_congr)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalSyntheticDivision (qone)
open RationalGaussianEmbedding (embed)
open RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integer (z : PTm n) : Fm PTm n :=
  (denominatorOf (fstT z) ≐ one) ⋏ (denominatorOf (sndT z) ≐ one)

def entries (C L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶ integer (entry (Syn.shift C) (var 0)))

ipra_subst integer [denominatorOf,one]
ipra_subst entries [subst_integer,Syn.subst_shift,Syn.shift_subst]

theorem integer_congr {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) (h : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer a :=
  .andI ((denominator_congr (congrFst eq)).eqTrans h.andE₁) ((denominator_congr (congrSnd eq)).eqTrans h.andE₂)

theorem embedded (a : PTm n) (h : Γ ⊢[PRAAx] denominatorOf a ≐ one) : Γ ⊢[PRAAx] integer (embed a) := by
  have den : Γ ⊢[PRAAx] denominatorOf (RationalArithmetic.recode a) ≐ one := by
    unfold RationalArithmetic.recode
    ipra_rw [h]
    exact RationalIntegerNormalization.normalize_unit_denominator _
  exact .andI ((denominator_congr (fst_pair _ _)).eqTrans den)
    ((denominator_congr (snd_pair _ _)).eqTrans integer_zero)

theorem zero_integral : Γ ⊢[PRAAx] integer (qzero : PTm n) :=
  integer_congr RationalGaussianEmbedding.embed_zero.eqSymm (embedded _ integer_zero)

theorem one_integral : Γ ⊢[PRAAx] integer (qone : PTm n) :=
  integer_congr RationalGaussianEmbedding.embed_one.eqSymm (embedded _ integer_one)

theorem sum_integer (a b : PTm n) (ha : Γ ⊢[PRAAx] integer a) (hb : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer (qadd a b) :=
  .andI ((denominator_congr (fst_pair _ _)).eqTrans (integer_add _ _ ha.andE₁ hb.andE₁))
    ((denominator_congr (snd_pair _ _)).eqTrans (integer_add _ _ ha.andE₂ hb.andE₂))

theorem product_integer (a b : PTm n) (ha : Γ ⊢[PRAAx] integer a) (hb : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer (qmul a b) :=
  .andI ((denominator_congr (fst_pair _ _)).eqTrans
    (integer_add _ _ (integer_multiply _ _ ha.andE₁ hb.andE₁)
      (integer_negative _ (integer_multiply _ _ ha.andE₂ hb.andE₂))))
    ((denominator_congr (snd_pair _ _)).eqTrans
      (integer_add _ _ (integer_multiply _ _ ha.andE₁ hb.andE₂) (integer_multiply _ _ ha.andE₂ hb.andE₁)))

theorem negative_integer (a : PTm n) (ha : Γ ⊢[PRAAx] integer a) : Γ ⊢[PRAAx] integer (qnegative a) :=
  .andI ((denominator_congr (fst_pair _ _)).eqTrans (integer_negative _ ha.andE₁))
    ((denominator_congr (snd_pair _ _)).eqTrans (integer_negative _ ha.andE₂))

theorem difference_integer (a b : PTm n) (ha : Γ ⊢[PRAAx] integer a) (hb : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer (qsub a b) := sum_integer a _ ha (negative_integer b hb)

theorem entry_at (C L i : PTm n) (h : Γ ⊢[PRAAx] entries C L) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] integer (entry C i) :=
  .impE (by simpa [entries] using h.allE i) hi

#print axioms product_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumGaussianIntegral
