import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleField

/-! Canonical sequence and rectangular table programs admit
entrywise comparison even if they use different cell terms and
data. This lets us compare the reconstructed coefficient tables
with direct algebraic tables as codes. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open TerminalThetaPolynomial (response support group)
open GaussianRationalFiberVandermonde (row table_row subst_table subst_row)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameList (X Y k : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))

def sameCells (X Y h k : PTm n) := Fm.all (lt (var 0) (Syn.shift h) ⟶
  sameList (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) (Syn.shift k))

ipra_subst sameList [Syn.subst_shift,Syn.shift_subst]
ipra_subst sameCells [Syn.subst_shift,Syn.shift_subst]

theorem list_ext (f g : PTm 2) (k x y : PTm n)
    (h : Γ ⊢[PRAAx] sameList (sequence f k x) (sequence g k y) k) :
    Γ ⊢[PRAAx] sequence f k x ≐ sequence g k y := by
  refine sequence_congr_bounded f g k x y ?_
  ipra_enter [hi] with [h] using [subst_sameList]
  ipra_scope i sh Δ shifting [x,y]
  ipra_specialize h at i as e with [hi] using [sameList]
  exact (sequence_decode f (x := x') hi).eqSymm.eqTrans (e.eqTrans (sequence_decode g (x := y') hi))

theorem row_ext (f g : PTm 3) (a b x y i : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b)
    (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] entry (table f a b x) i ≐ entry (table g a b y) i := by
  ipra_specialize h at i as e with [hi] using [sameCells]
  have u := table_row f a b x i hi
  have v := table_row g a b y i hi
  ipra_rw [u,v] at e
  exact u.eqTrans ((list_ext _ _ _ _ _ e).eqTrans v.eqSymm)

theorem table_ext (f g : PTm 3) (a b x y : PTm n)
    (h : Γ ⊢[PRAAx] sameCells (table f a b x) (table g a b y) a b) :
    Γ ⊢[PRAAx] table f a b x ≐ table g a b y := by
  refine list_ext _ _ _ _ _ ?_
  unfold sameList
  ipra_enter [hi] with [h] using [subst_sameCells,subst_table]
  exact row_ext f g _ _ _ _ _ h hi

#print axioms list_ext
#print axioms row_ext
#print axioms table_ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
