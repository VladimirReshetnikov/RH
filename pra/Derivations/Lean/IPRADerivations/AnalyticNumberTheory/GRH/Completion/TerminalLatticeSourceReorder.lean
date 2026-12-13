import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceTable

/-! Reordering preserves the radius and monic residual of every
sample. The separation follows from the fixed reference labels,
so the denominator for the gap is independent of precision. -/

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

open TerminalGeneratorGap (divisor)
open TerminalLatticeChart (labelled_gap)

theorem reordered (F m S D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] le (budget F m (anchor F m)) S)
    (ht : Γ ⊢[PRAAx] le (clock F m D) S) :
    Γ ⊢[PRAAx] length (table F m S) ≐ m ⋏ images (table F m S) m (radius F m) ⋏
      separation (table F m S) (divisor (gap F m)) ⋏
      rootTests (ascending F m) (table F m S) m D := by
  have a := solve F m _ (budget F m (anchor F m)) hm h (Common.one_le_succ _) (le_refl _)
  have b := solve F m _ _ hm h hd ht
  have p := (labels _ _ _ hm h hs).andE₁
  have c := b.andE₂.andE₁
  have e := b.andE₂.andE₂.andE₂
  refine .andI (table_length _ _ _) (.andI ?_ (.andI ?_ ?_))
  · unfold images
    ipra_enter [hi] with [c,p]
    ipra_scope i sh Δ shifting [F,m,S]
    ipra_specialize p at i as u with [hi] using [paired]
    ipra_specialize c at (pick (reference F' m') (points F' m' S') m' (anchor F' m') i)
      as v with [u.andE₁] using [images]
    exact bound_congr (table_at _ _ _ _ hi).eqSymm (.eqRefl _) (.eqRefl _) v
  · have late : Γ ⊢[PRAAx] lt (two*gap F m) (anchor F m) := by
      unfold anchor lt
      ipra_le sl (zero_le (gap F m))
    refine labelled_gap (reference F m) _ _ _ _ a.andE₁ (table_length _ _ _)
      (gap_positive _ _) a.andE₂.andE₂.andE₁ late ?_
    unfold TerminalLatticeChart.labels
    ipra_enter [hi] with [p]
    ipra_scope i sh Δ shifting [F,m,S]
    ipra_specialize p at i as u with [hi] using [paired]
    exact distance_congr (.eqRefl _) (table_at _ _ _ _ hi).eqSymm (.eqRefl _) (.eqRefl _) u.andE₂
  · unfold rootTests
    ipra_enter [hi] with [p,e]
    ipra_scope i sh Δ shifting [F,m,S]
    ipra_specialize p at i as u with [hi] using [paired]
    ipra_specialize e at (pick (reference F' m') (points F' m' S') m' (anchor F' m') i)
      as v with [u.andE₁] using [rootTests]
    ipra_rw [table_at F' m' S' i hi]
    exact v

#print axioms reordered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
