import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnitQuotient
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatios

/-! # Exact sizes of the two scalar inputs at every observation mesh

A quotient of a rational constant by one evaluates to that rational
without a root approximation error. The target radius condition can
therefore be checked once by cross multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed subst_embed scalarOne subst_scalarOne bounded_embed_iff strict_bound exact_bound)
open RationalMonicConstant (constant subst_constant)
open RationalMonicQuotient (quotient subst_quotient constant_by_one)
open RationalScalarRows (rows shaped subst_rows)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGeneratorMultiplier (caps)
open TerminalGeneratorProjection (subst_target)
open TerminalLatticeCyclic (normalized scale_positive)

section

variable {n : ℕ} {Γ : List (Fm PTm n)} {L j m q F i P : PTm n}

def constantLabels (P m q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    TerminalGeneratorProjection.target (Syn.shift P) (Syn.shift m) (var 0) ≐ embed (Syn.shift q))

ipra_subst constantLabels [Syn.subst_shift,Syn.shift_subst,subst_target,subst_embed]

theorem constant_target (G u : PTm n)
    (read : Γ ⊢[PRAAx] polynomial L j ≐ quotient (rows F m) (constant q m) (constant scalarOne m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target (get (pool G m L u) j) m i ≐ embed q := by
  have a : Γ ⊢[PRAAx] get (pool G m L u) j ≐ samples G (polynomial L j) m u :=
    pool_at _ _ _ _ _
  ipra_rw [a,read] using [subst_target,subst_samples,subst_polynomial,subst_quotient,
    subst_rows,subst_constant,subst_scalarOne,subst_embed]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans
    (constant_by_one q _ hm (sequence_length RationalScalarRows.body m F) (shaped F m))

theorem constant_labels (G u : PTm n)
    (read : Γ ⊢[PRAAx] polynomial L j ≐ quotient (rows F m) (constant q m) (constant scalarOne m) m) :
    Γ ⊢[PRAAx] constantLabels (get (pool G m L u) j) m q := by
  unfold constantLabels
  ipra_enter [hi] with [read] using [subst_target,subst_embed,subst_pool,subst_get,subst_polynomial,
    subst_quotient,subst_rows,subst_constant,subst_scalarOne]
  exact constant_target _ _ read hi

theorem constant_label_at (h : Γ ⊢[PRAAx] constantLabels P m q) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target P m i ≐ embed q := by
  ipra_elim h at i with [hi] using [constantLabels,subst_target,subst_embed]

theorem caps_iff_bound (U V : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantLabels P m q) :
    Γ ⊢[PRAAx] Fm.iff (caps P m U V) (bounded (embed q) U V) := by
  refine .andI ?_ ?_
  · ipra_enter [src] with [h,hm]
    ipra_specialize src at zero as bound with [hm] using [caps,subst_target]
    exact bound_congr (constant_label_at h hm) (.eqRefl _) (.eqRefl _) bound
  · ipra_enter [b] with [h]
    unfold caps
    ipra_enter [hi] with [b,h] using [subst_target,subst_embed,subst_constantLabels]
    exact bound_congr (constant_label_at h hi).eqSymm (.eqRefl _) (.eqRefl _) b

end

variable {Γ : List (Fm PTm 1)} {P m q : PTm 1}

def scalarPrice (q U V S T : PTm 1) :=
  le (zabs (numeratorOf q)*V) (U*denominatorOf q) ⋏ le one V ⋏ lt (U*T) (S*V)

theorem scalar_iff (U V S T : PTm 1) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantLabels P m q) :
    Γ ⊢[PRAAx] Fm.iff (scalar P m U V S T) (scalarPrice q U V S T) := by
  have e := caps_iff_bound U V hm h
  refine .andI ?_ ?_
  · ipra_enter [src] with [e]
    exact .andI ((bounded_embed_iff q U src.andE₂.andE₁).iffMp (e.iffMp src.andE₁)) src.andE₂
  · ipra_enter [src] with [e]
    exact .andI (e.iffMpr ((bounded_embed_iff q U src.andE₂.andE₁).iffMpr src.andE₁)) src.andE₂

theorem necessary_rate {U V S T D : PTm 1} {a : ZT 1} (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantLabels P m q)
    (hd : Γ ⊢[PRAAx] le one D) (rep : Γ ⊢[PRAAx] RationalArithmetic.represents q a D)
    (price : Γ ⊢[PRAAx] scalar P m U V S T) :
    Γ ⊢[PRAAx] lt (zabs a*T) (S*D) :=
  strict_bound hd price.andE₂.andE₁ rep ((caps_iff_bound U V hm h).iffMp price.andE₁) price.andE₂.andE₂

theorem exact_rate {S T D : PTm 1} {a : ZT 1} (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] constantLabels P m q)
    (hd : Γ ⊢[PRAAx] le one D) (rep : Γ ⊢[PRAAx] RationalArithmetic.represents q a D)
    (gap : Γ ⊢[PRAAx] lt (zabs a*T) (S*D)) :
    Γ ⊢[PRAAx] scalar P m (zabs a) D S T :=
  .andI ((caps_iff_bound _ _ hm h).iffMpr (exact_bound hd rep)) (.andI hd gap)

#print axioms necessary_rate
#print axioms exact_rate
#print axioms constant_target
#print axioms constant_labels
#print axioms caps_iff_bound
#print axioms scalar_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
