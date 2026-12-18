import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableAddressRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarEstimates

/-! # The two ratio addresses and the whole basis segment are real

The scalar comparison can be made on the initial list. Extend the
dictionary by the identity across both ratios and the rational support.
The price for the full list still enters the tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 10700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length append_length extendByIdentity stores stores_append stores_right stores_self subst_length subst_stores)
open GaussianRationalConjugation (point_congr point_embed)
open GaussianRationalMonicReduction (singleton_length)
open RationalConstantMatrix (segment segment_length subst_segment)
open RationalGaussianEmbedding (embed scalarOne)
open RationalMonicConstant (constant)
open TerminalTraceGram (Data)

section

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F L m u i j k o X r Y W g v : PTm n}

theorem real_of_embedded (e : Γ ⊢[PRAAx] evaluation W m i j ≐ embed g) :
    Γ ⊢[PRAAx] realAt W m i j :=
  (point_congr e).eqTrans ((point_embed _).eqTrans e.eqSymm)

private theorem suffix_entry
    (hi : Γ ⊢[PRAAx] lt i m)
    (gap : Γ ⊢[PRAAx] o ≐ succ (succ k))
    (size : Γ ⊢[PRAAx] length L ≐ o + X*r)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (a : Γ ⊢[PRAAx] evaluation (pool F m L u) m i k ≐ embed g)
    (b : Γ ⊢[PRAAx] evaluation (pool F m L u) m i (succ k) ≐ embed v)
    (lo : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j (length L)) :
    Γ ⊢[PRAAx] realAt (pool F m L u) m i j := by
  ipra_cases (lt_or_eq_of_le lo) as [after,first] with [hi,gap,size,stored,a,b,hj]
  · ipra_cases (lt_or_eq_of_le after) as [tail,second] with [hi,gap,size,stored,b,hj]
    · have start := le_congr gap.eqSymm (.eqRefl _) tail
      have h := TableAddress.decode_address start (lt_congr (.eqRefl _) size hj)
      have e := evaluation_congr (pool F m L u) m i h.andE₂.andE₂
      exact real_of_embedded (e.eqSymm.eqTrans (support_target F u hi stored h.andE₁ h.andE₂.andE₁))
    · exact real_of_embedded ((evaluation_congr (pool F m L u) m i second.eqSymm).eqTrans b)
  · exact real_of_embedded ((evaluation_congr (pool F m L u) m i first.eqSymm).eqTrans a)

theorem real_basis_suffix
    (hi : Γ ⊢[PRAAx] lt i m)
    (gap : Γ ⊢[PRAAx] o ≐ succ (succ k))
    (size : Γ ⊢[PRAAx] length L ≐ o + X*r)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (a : Γ ⊢[PRAAx] evaluation (pool F m L u) m i k ≐ embed g)
    (b : Γ ⊢[PRAAx] evaluation (pool F m L u) m i (succ k) ≐ embed v) :
    Γ ⊢[PRAAx] realSuffix (pool F m L u) m i k := by
  unfold realSuffix
  ipra_enter [lo,hj] with [hi,gap,size,stored,a,b] using [subst_realAt,subst_evaluation,subst_pool,
    subst_length,subst_stores,subst_segment,RationalGaussianEmbedding.subst_embed]
  exact suffix_entry hi gap size stored a b lo (lt_congr (.eqRefl _) (pool_size _ _ _ _) hj)

#print axioms real_basis_suffix

end

variable {Γ : List (Fm PTm 1)}

theorem basis_partners (a : Data 1) (L g v r Y u i D R : PTm 1)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (p : Γ ⊢[PRAAx] prefixPartners a.generator a.degree L u i D R)
    (hR : Γ ⊢[PRAAx] le one R) :
    let m := a.degree
    let B := constant scalarOne m
    let P := ratioList a L (constant g m) B (constant v m) B
    let T := length L + one + one + a.support*r
    Γ ⊢[PRAAx] partnerDistances (pool a.generator m (a.basisCut P r Y) u)
      (extendByIdentity D (length L) (succ T)) m i R := by
  intro m B P T
  let M := a.basisCut P r Y
  have pair := basis_labels (Γ := Γ) a L g v r Y r u
  have gap : Γ ⊢[PRAAx] length P ≐ length L + one + one :=
    (append_length _ _).eqTrans (congrAdd ((append_length _ _).eqTrans
      (congrAdd (.eqRefl _) (singleton_length _))) (singleton_length _))
  have size : Γ ⊢[PRAAx] length M ≐ length P + a.support*r :=
    (append_length _ _).eqTrans (congrAdd (.eqRefl _) (segment_length _ _ _ _))
  have sz : Γ ⊢[PRAAx] length M ≐ T := size.eqTrans (congrAdd gap (.eqRefl _))
  have stored : Γ ⊢[PRAAx] stores M zero L :=
    stores_append _ (stores_append _ (stores_append _ (stores_self _)))
  have lo : Γ ⊢[PRAAx] lt (length L) (length M) :=
    lt_congr (.eqRefl _) sz.eqSymm (by unfold T; ipra_le 1 + 𝔞 a.support * 𝔞 r)
  refine extended_partners sz stored lo ?_ p hR
  exact real_basis_suffix hi (gap.eqTrans (by ipra_ring)) size (stores_right P _)
    (constant_label_at pair.andE₁ hi) (constant_label_at pair.andE₂ hi)

#print axioms basis_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
