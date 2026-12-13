import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceMatching

/-! A fixed label identifies the same root through an intermediate list.
Only the last list needs a separation test. The precision of the final
estimate is that of the intermediate-to-final comparison. -/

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

private theorem nearby (C m Q R i j : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] le one R) (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (hj : Γ ⊢[PRAAx] lt j m)
    (u : Γ ⊢[PRAAx] distanceBounded (entry C j) (entry C i) (one+one+one) R) :
    Γ ⊢[PRAAx] le j i := by
  ipra_cases (lt_or_le i j) as [l,r] with [hc,hj,sep,hq,hr,u,late]
  · have low := GaussianRationalSeparatedDeflation.separated_at C Q i j sep (lt_congr (.eqRefl _) hc.eqSymm hj) l
    have bad := GaussianRationalLowerOrder.lower_upper_order _ one Q _ R hq hr low u
    exact le_lt_absurd _ (le_congr (one_mul _) (.eqRefl _) bad) late
  · exact r

def marked (A B m R i : PTm n) := entry B (pick A B m R i)
ipra_subst marked

theorem consistent (A B C m Q R D i : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (deep : Γ ⊢[PRAAx] le R D) (hi : Γ ⊢[PRAAx] lt i m)
    (ab : Γ ⊢[PRAAx] paired A B m R) (ac : Γ ⊢[PRAAx] paired A C m R)
    (bc : Γ ⊢[PRAAx] paired B C m D) :
    Γ ⊢[PRAAx] distanceBounded (marked A B m R i) (marked A C m R i) one D := by
  have hr := le_trans (Common.one_le_succ _) late
  ipra_specialize ab at i as b with [hi] using [paired]
  ipra_specialize ac at i as c with [hi] using [paired]
  let j := pick A B m R i
  have hj : Γ ⊢[PRAAx] lt j m := b.andE₁
  ipra_specialize bc at j as t with [hj] using [paired]
  have s := distance_triangle_same _ _ _ _ _ _ hr (distance_symmetric _ _ _ _ hr c.andE₂) b.andE₂
  have u := distance_triangle_same _ _ _ _ _ _ hr s
    (GaussianRationalDistanceOrder.distance_radius_mono_den hr deep t.andE₂)
  have eq := le_antisymm (nearby _ _ _ _ _ _ hc hq hr sep late c.andE₁ u)
    (nearby _ _ _ _ _ _ hc hq hr sep late t.andE₁ (distance_symmetric _ _ _ _ hr u))
  exact distance_congr (.eqRefl _) (entry_congr (.eqRefl _) eq.eqSymm) (.eqRefl _) (.eqRefl _) t.andE₂

#print axioms consistent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
