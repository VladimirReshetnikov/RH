import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGenerator

/-! Encode the constant one by denominator one and an observation
equal to one at every label. Its first m sampled traces are exactly
the first m generator traces, even before any estimate for rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalSyntheticDivision (qone)
open RationalGaussianEmbedding (embed_congr)
open RationalIntegerNormalization (normalize_integer)
open TerminalCrossScalar (rows)
open TerminalIndexedColumn (first equal)
open TerminalLatticeMoments (unit_of_moments)
open TerminalLatticeUntwisted (isOne)
open TerminalTraceGenerator (pure pure_at labels label_at powers traces element regular)
open TerminalTraceRecovery (signed trace at_matrix at_polynomial matrix moments)
open TerminalTraceSamples (body_at total term subst_term samples packed sampleBody subst_packed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packet (m : PTm n) := pairT one (sequence qone m zero)
ipra_subst packet

theorem denominator (m : PTm n) : Γ ⊢[PRAAx] fstT (packet m) ≐ one := fst_pair _ _

theorem at_label (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (sndT (packet m)) i ≐ qone := by
  refine (entry_congr (snd_pair one (sequence qone m zero)) (.eqRefl i)).eqTrans
    ((sequence_decode qone (x := zero) hi).eqTrans ?_)
  ipra_eval

private theorem term_congr {u v : PTm n} (i : PTm n) (a : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] term u i ≐ term v i := by
  ipra_congr (term (var 0) (var 1) : PTm 2) with [a,.eqRefl i]

private theorem unit_scale (a : ZT n) : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat one*a) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem sums (A m i : PTm n) :
    Γ ⊢[PRAAx] total (labels A (packet m) m) m i ≐ total (pure A m) m i := by
  unfold total
  ipra_qsum_congr [hj]
  ipra_scope j sh Δ shifting [A,m,i]
  have h := label_at A' (packet m') m' j hj
  have a := h.eqTrans ((congrPairT (.eqRefl _) (at_label m' j hj)).eqTrans (pure_at A' m' j hj).eqSymm)
  refine (body_at _ _ _).eqTrans (Prf.eqTrans ?_ (body_at _ _ _).eqSymm)
  exact term_congr i' a

private theorem read (U m L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (samples U m L) i ≐ packed (total U m i) := by
  refine (sequence_decode sampleBody (x := pairT U m) hi).eqTrans ?_
  ipra_eval [sampleBody]

theorem sample (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (traces A (packet m) m) i ≐ entry (powers A m) i := by
  have a := read (labels A (packet m) m) m m i hi
  have b := read (pure A m) m (m+m) i (lt_of_lt_of_le hi (le_add_right _ _))
  refine a.eqTrans (Prf.eqTrans ?_ b.eqSymm)
  ipra_congr (packed (var 0) : PTm 1) with [sums A m i]

theorem first_column (A m : PTm n) (rank : Γ ⊢[PRAAx] regular A m) :
    Γ ⊢[PRAAx] first (moments (powers A m) (element A m (packet m)) m) (matrix (powers A m) m) m := by
  unfold first equal
  ipra_enter [hi] with [rank]
  ipra_scope i sh Δ shifting [A,m]
  have hm := le_trans (Common.one_le_succ i) hi
  have a := at_polynomial (powers A' m') (traces A' (packet m') m') (fstT (packet m')) m' i rank hi
  have b := at_matrix (powers A' m') m' i zero hi hm
  refine a.eqTrans (Prf.eqTrans (embed_congr ?_) b.eqSymm)
  apply normalize_integer _ _ _ (le_congr (.eqRefl one) (denominator m').eqSymm (le_refl one))
  unfold signed
  ipra_rw [denominator m',sample A' m' i hi,add_zero i] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  exact unit_scale (signed (powers A' m') i)

theorem acts_as_one (F A m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (rank : Γ ⊢[PRAAx] regular A m) :
    Γ ⊢[PRAAx] isOne F (rows (element A m (packet m)) m) m :=
  unit_of_moments F (powers A m) (element A m (packet m)) m hm rank (first_column A m rank)

#print axioms sums
#print axioms acts_as_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
