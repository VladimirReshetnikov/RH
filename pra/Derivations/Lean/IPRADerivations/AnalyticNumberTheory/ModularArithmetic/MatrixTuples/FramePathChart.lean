import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameSliceTransport

/-! # Product of the forward and return counts

The three maps send a form to a forward neighbor, a vector at that
neighbor to a return vertex, and a vector at the starting point to
its line destination. Only their pointwise compatibility is required.
No count identity is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations
open NaturalHistogram (routed)
open FamilyComposition (mapFamily map_family_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g r h : PTm 2} {p t i U x y z j m : PTm n}

def returnData (p t i z k : PTm n) := pairT (lineIncidenceArgs p t i) (pairT z k)

def returnColumn (h : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  returnCount h (fstT a) (fstT (sndT a)) (sndT (sndT a)) (pairT (var 0) (fstT b)) (sndT b)

def pathChart (g r h : PTm 2) (p t i x y z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶
    mul (Syn.shift p) one (Syn.shift t) one (var 0)
      (basisColumn (Syn.shift p) (Syn.shift t) (Syn.shift i) one) ≐ unit (Syn.shift p) one ⟶
    sliceAgrees g h (Syn.shift p) (Syn.shift t) (Syn.shift i) (var 0)
      (Syn.shift y) (pairT (inst2 r (var 0) (Syn.shift x)) (Syn.shift z)))

ipra_subst returnData [subst_lineIncidenceArgs]
ipra_subst pathChart [Syn.subst_shift,Syn.shift_subst,subst_mul,subst_unit,subst_basisColumn,
  subst_sliceAgrees,subst_inst2]

theorem returnColumn_at (h : PTm 2) (p t i l z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (returnColumn h) l (returnData p t i z k) ≐
      returnCount h p t i (pairT l z) k := by
  ipra_eval [returnColumn,returnData,lineIncidenceArgs,subst_returnCount]

theorem pathChart_at (paths : Γ ⊢[PRAAx] pathChart g r h p t i x y z)
    (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] sliceAgrees g h p t i U y (pairT (inst2 r U x) z) := by
  ipra_elim paths at U with [hu,hit] using [pathChart,subst_mul,subst_unit,subst_basisColumn,
    subst_sliceAgrees,subst_inst2]

theorem formSums_of_chart (k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] pathChart g r h p t i x y z) :
    Γ ⊢[PRAAx] formSums (destinationBit g) (mapFamily (returnColumn h) r) p t i
      (pairT y k) (pairT (returnData p t i z k) x) := by
  unfold formSums
  ipra_enter [hu,hit] with [hp,hi,paths] using [subst_pathChart,subst_returnData,subst_mul,subst_unit,
    subst_basisColumn,subst_inst2,NaturalGram.subst_dot,subst_rowIncidenceData]
  exact ipra_chain [map_family_at _ _ _ _ _, returnColumn_at _ _ _ _ _ _ _,
    returnCount_slice _ hp hi hu hit (pathChart_at paths hu hit)]

theorem path_count_of_chart (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (fixes : Γ ⊢[PRAAx] lineValue g p t i y j)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw p t)) ⟶
      lt (inst2 r (var 0) (Syn.shift x)) (Syn.shift m)))
    (paths : Γ ⊢[PRAAx] pathChart g r h p t i x y z) :
    Γ ⊢[PRAAx] NaturalGram.dot (oB (routed formBit r)) (returnColumn h) m
      (forwardData p t i x) (returnData p t i z k) ≐
      pw p (monus t two) * (eqb j k + chartCount g p t y k) :=
  path_count hp ht hi fixes fit (formSums_of_chart k hp.andE₁ hi paths)

#print axioms returnColumn_at
#print axioms pathChart_at
#print axioms formSums_of_chart
#print axioms path_count_of_chart

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
