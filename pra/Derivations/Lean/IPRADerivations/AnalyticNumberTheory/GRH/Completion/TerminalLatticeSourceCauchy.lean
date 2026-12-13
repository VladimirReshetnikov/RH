import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceLabels

/-! The labels are Cauchy with an explicit modulus. The argument works
at arbitrary later solver clocks, including a grid shared with other
computations. No consistency in the ordering of the sample lists is
assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open TerminalLatticeMixed (scalarRead rootTests coefficientPacket)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalEulerQuotient (original subst_original)
open RationalGaussianEmbedding (embed embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianExactMonicSampleBounds (samples samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius requiredDenominator exact_sample_separation bezoutIdentity)
open GaussianRationalSeparatedDeflation (separation)
open GaussianPolynomialMonicCompanion (monic_head monic_length values_length)
open RationalMonicExactEmbeddingCap (residualNumerator pairGap pair_gap_positive actual_root_rows)
open TerminalGeneratorHankel (images)

open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono
  distance_congr)
open TerminalGeneratorProduct (paired pairedAt pick)
open TerminalGeneratorSeparation (matching)
open TerminalGeneratorCover (permutation invert)
open TerminalGeneratorSide (cover)

theorem sample_bound (F m S T d i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hs : Γ ⊢[PRAAx] le (stage F m d) S) (ht : Γ ⊢[PRAAx] le (stage F m d) T)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (sample F m S i) (sample F m T i) one (anchor F m+d) := by
  let D := budget F m (anchor F m+d)
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have a := solve F m S D hm h hd (le_trans (le_add_right _ _) hs)
  have b := solve F m T D hm h hd (le_trans (le_add_right _ _) ht)
  have p : Γ ⊢[PRAAx] le (budget F m (anchor F m)) (stage F m d) :=
    le_trans (budget_mono F m _ _ (le_add_right _ _)) (le_add_left _ _)
  have left := (labels F m S hm h (le_trans p hs)).andE₁
  have right := (labels F m T hm h (le_trans p ht)).andE₁
  have hr : Γ ⊢[PRAAx] le one (anchor F m+d) :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  have z := select F (points F m S) m (radius F m) (anchor F m+d) T hm
    (radius_positive _) hr (le_trans (le_add_left _ _) ht) a.andE₂.andE₁ a.andE₂.andE₂.andE₂
  exact consistent _ _ _ _ _ _ _ _ b.andE₁ (gap_positive F m) b.andE₂.andE₂.andE₁
    (le_refl _) (le_add_right _ _) hi left right z

theorem cauchy (F m d r s i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hr : Γ ⊢[PRAAx] le d r) (hs : Γ ⊢[PRAAx] le d s)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] distanceBounded (named F m r i) (named F m s i) one (anchor F m+d) :=
  sample_bound _ _ _ _ _ _ hm h (stage_mono _ _ _ _ hr) (stage_mono _ _ _ _ hs) hi

#print axioms sample_bound
#print axioms cauchy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
