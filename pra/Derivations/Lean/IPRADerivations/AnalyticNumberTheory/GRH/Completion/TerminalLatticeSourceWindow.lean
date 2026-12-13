import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceCertified

/-! Fund the original row-dependent precision for all mixed powers
at once. The entire table, including the action input and trace target,
is fixed before calling the labelled root solver. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (requestAt subst_requestAt subst_numerical testedTable
  samples samples_of_table)

def pointCost (p c F G m H D j : PTm n) :=
  rowCost F G m j (two * requestAt p c (rows F m) G m H D j)

def windowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let z := fstT (sndT (var 1))
  pointCost (fstT a) (sndT a) (fstT b) (sndT b) (fstT z) (sndT z)
    (sndT (sndT (var 1))) (var 0)

def windowCost (p c F G m L H D : PTm n) := ap2 (sumF windowBody) L
  (pairT (pairT (pairT p c) (pairT F G)) (pairT (pairT m H) D))

def window (p c F G m L H D r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ numerical (Syn.shift G) (Syn.shift m)
    (observed (Syn.shift F) (Syn.shift m) (Syn.shift r))
    (targetTable (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift L))
    (var 0) (requestAt (Syn.shift p) (Syn.shift c) (rows (Syn.shift F) (Syn.shift m))
      (Syn.shift G) (Syn.shift m) (Syn.shift H) (Syn.shift D) (var 0)))

ipra_subst pointCost [subst_rows]
ipra_subst windowCost
ipra_subst window [Syn.subst_shift,Syn.shift_subst,subst_rows]

theorem window_paid (p c F G m L H D j : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (pointCost p c F G m H D j) (windowCost p c F G m L H D) := by
  have e : Γ ⊢[PRAAx] inst2 windowBody j
      (pairT (pairT (pairT p c) (pairT F G)) (pairT (pairT m H) D)) ≐
      pointCost p c F G m H D j := by
    ipra_eval [windowBody]
  exact le_congr e (.eqRefl _) (term_le_sum windowBody hj)

theorem request_positive (p c F G m H D j : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (requestAt p c F G m H D j) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) (TerminalLatticeMixed.positive _ _ _ _ hd)

theorem certified_window (p c F G m L H D r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le (windowCost p c F G m L H D) r) :
    Γ ⊢[PRAAx] window p c F G m L H D r := by
  unfold window
  ipra_enter [hj] with [hm,int,rank,shape,hd,hr] using [subst_rowShape,subst_rows]
  ipra_scope j sh Δ shifting [p,c,F,G,m,L,H,D]
  have u := window_paid p' c' F' G' m' L' H' D' j hj
  exact certified_row _ _ _ _ _ _ _ hm int rank shape hj
    (request_positive _ _ _ _ _ _ _ _ hd) (le_trans u hr)

#print axioms certified_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
