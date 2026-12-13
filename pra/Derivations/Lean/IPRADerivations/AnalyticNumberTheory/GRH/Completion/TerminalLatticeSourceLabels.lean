import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceConsistency

/-! Use one reference list, chosen from the polynomial, to identify
the roots on every finer mesh. The reference fixes only the labels.
The accuracy of a comparison can be increased independently. -/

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

def anchor (F m : PTm n) := succ ((one+one+one)*gap F m)
def budget (F m D : PTm n) := resolution m (radius F m) D
def reference (F m : PTm n) := points F m (clock F m (budget F m (anchor F m)))
def stage (F m d : PTm n) :=
  let R := budget F m (anchor F m+d)
  clock F m R + R
def sample (F m S i : PTm n) := marked (reference F m) (points F m S) m (anchor F m) i
def named (F m d i : PTm n) := sample F m (stage F m d) i

ipra_subst anchor
ipra_subst budget
ipra_subst reference
ipra_subst stage
ipra_subst sample
ipra_subst named

theorem budget_mono (F m R D : PTm n) (h : Γ ⊢[PRAAx] le R D) :
    Γ ⊢[PRAAx] le (budget F m R) (budget F m D) :=
  Order.succ_le_succ (mul_le_mul_left _ (pw_le_pw _ h))

theorem stage_mono (F m d e : PTm n) (h : Γ ⊢[PRAAx] le d e) :
    Γ ⊢[PRAAx] le (stage F m d) (stage F m e) := by
  have b := budget_mono F m _ _ (add_le_add_left (anchor F m) h)
  exact Common.add_le_add (Order.succ_le_succ (add_le_add_left _ (mul_le_mul_left _ b))) b

theorem labels (F m S : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hs : Γ ⊢[PRAAx] le (budget F m (anchor F m)) S) :
    Γ ⊢[PRAAx] paired (reference F m) (points F m S) m (anchor F m) ⋏
      matching (reference F m) (points F m S) m (anchor F m) ⋏
      cover (reference F m) m (points F m S) (anchor F m) := by
  have a := solve F m _ (budget F m (anchor F m)) hm h (Common.one_le_succ _) (le_refl _)
  have late : Γ ⊢[PRAAx] lt (two*gap F m) (anchor F m) := by
    unfold anchor lt
    ipra_le sl (zero_le (gap F m))
  exact match_grid F (reference F m) m (radius F m) (gap F m) _ S hm a.andE₁
    (radius_positive _) (gap_positive _ _) late hs a.andE₂.andE₁ a.andE₂.andE₂.andE₁ a.andE₂.andE₂.andE₂

#print axioms labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
