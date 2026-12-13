import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceRoots

/-! The Euler multiplication rank supplies a separation bound independent
of the requested precision. Both Bézout cofactors, the denominator of
the separation radius and the root-list clock are explicit programs. -/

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

open TerminalEulerRank (U E solved)
open TerminalCrossInverse (cofactor separable subst_cofactor)
open GaussianRationalPolynomialBuffers (appendZero subst_appendZero)

def left (F m : PTm n) := cofactor (original F m) m (U F m) (pred m) (E F m) m
def right (F m : PTm n) := appendZero (U F m)
def gap (F m : PTm n) := pairGap (rows F m) (right F m) m
def threshold (F m : PTm n) := requiredDenominator (original F m) (left F m) (right F m) m
def clock (F m D : PTm n) := succ (threshold F m + cost F m * D)

ipra_subst left [subst_cofactor]
ipra_subst right [subst_appendZero]
ipra_subst gap [subst_rows]
ipra_subst threshold
ipra_subst clock

theorem bezout (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] bezoutIdentity (original F m) (left F m) (right F m) :=
  separable _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _)
    ((values_length _ m _).eqTrans (RationalIntegerNormalization.positive_form hm)) (solved _ _ hm h)

theorem gap_positive (F m : PTm n) : Γ ⊢[PRAAx] le one (gap F m) :=
  pair_gap_positive _ _ _

theorem distinct (F m S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hs : Γ ⊢[PRAAx] le one S) (ht : Γ ⊢[PRAAx] le (threshold F m) S) :
    Γ ⊢[PRAAx] separation (points F m S) (gap F m) :=
  exact_sample_separation _ _ _ _ _ (monic_length _ _ _) (monic_head _ _ _) hm hs
    (bezout _ _ hm h) ht

theorem solve (F m S D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (pay : Γ ⊢[PRAAx] le (clock F m D) S) :
    Γ ⊢[PRAAx] length (points F m S) ≐ m ⋏ images (points F m S) m (radius F m) ⋏
      separation (points F m S) (gap F m) ⋏ rootTests (ascending F m) (points F m S) m D := by
  have s := le_trans (Common.one_le_succ _) pay
  have a := le_of_lt pay
  exact .andI (count _ _ _) (.andI (point_bounds _ _ _ hm s)
    (.andI (distinct _ _ _ hm h s (le_trans (le_add_right _ _) a))
      (test _ _ _ _ hm s hd (le_trans (le_add_left _ _) a))))

#print axioms bezout
#print axioms solve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
