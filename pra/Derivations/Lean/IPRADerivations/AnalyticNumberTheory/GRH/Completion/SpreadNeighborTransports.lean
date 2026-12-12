import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCharts

/-! Convert orientation-dependent charts into the ordinary
transport table. The extra label of a mark is decided before
the independent transport index b is read. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTransports

open_ipra
open SpreadMassOrbit (Classes)
open SpreadMassTransports (injection transports)
open SpreadNeighborOrientation
open SpreadNeighborCharts
open SpreadNeighborSlots (mark action send)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image (C : Classes) (W : PTm 2) (P b j t K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (src : Γ ⊢[PRAAx] le one (inst2 C.sourceOrder j x) ⋏
      inst2 C.source j x*inst2 C.sourceOrder j x ≐ K)
    (h : Γ ⊢[PRAAx] le one (inst2 C.source j x) ⋏
      chart C W (mark K P) (action K P (inst2 C.source j x)) j t x)
    (hb : Γ ⊢[PRAAx] lt b (inst2 C.sourceOrder j x)) :
    Γ ⊢[PRAAx] lt (forwardAt C b P j t K x) (K*inst2 C.ambientOrder t x) ⋏
      (backAt C (forwardAt C b P j t K x) j t K x ≐ pairT P b) := by
  have a := h.andE₂.andE₂.andE₂
  refine .andI (SpreadNeighborSlots.send_lt h.andE₁ src.andE₂ hb a.andE₁) ?_
  unfold backAt
  apply SpreadNeighborSlots.decode hK h.andE₁ src.andE₁ src.andE₂ hb
  exact (congrInst2 C.back (SpreadNeighborSlots.read hK h.andE₁ src.andE₂ hb)
    (.eqRefl _)).eqTrans a.andE₂

theorem inject (C : Classes) (W : PTm 2) (P j t K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (src : Γ ⊢[PRAAx] le one (inst2 C.sourceOrder j x) ⋏
      inst2 C.source j x*inst2 C.sourceOrder j x ≐ K)
    (h : Γ ⊢[PRAAx] le one (inst2 C.source j x) ⋏
      chart C W (mark K P) (action K P (inst2 C.source j x)) j t x) :
    Γ ⊢[PRAAx] injection (forward C) (back C) (inst2 C.sourceOrder j x)
      (K*inst2 C.ambientOrder t x) P (pairT j (pairT t (pairT K x))) := by
  ipra_enter [hb] with [hK,src,h] using [subst_chart,SpreadNeighborSlots.subst_mark,
    SpreadNeighborSlots.subst_action]
  ipra_rw [forward_at,back_at]
  exact image C W _ _ _ _ _ _ hK src h hb

theorem column (C : Classes) (W : PTm 2) (t j J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (src : Γ ⊢[PRAAx] le one (inst2 C.sourceOrder j x) ⋏
      inst2 C.source j x*inst2 C.sourceOrder j x ≐ K)
    (h : Γ ⊢[PRAAx] marks C W t J K x) :
    Γ ⊢[PRAAx] transports (labels C W) (forward C) (back C)
      (inst2 C.sourceOrder j x) (K*inst2 C.ambientOrder t x)
      (K*inst2 C.marks t x) j (inst2 C.owner j x) t
      (pairT t (pairT K x)) (pairT j (pairT t (pairT K x))) := by
  ipra_enter [hP,e] with [hK,src,h] using [subst_marks,SpreadMassTransports.subst_injection]
  ipra_rw [labels_at] at e
  have chartRead := selected C W _ _ _ _ _ _ hK h hP e
  exact .andI chartRead.andE₂.andE₂.andE₁ (inject C W _ _ _ _ _ hK src chartRead)

theorem test (C : Classes) (W : PTm 2) (t j N J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] ready C W N J K x)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] SpreadMassOrbit.test (expand C W) t j (pairT K x) := by
  have src := source C _ _ _ _ h.andE₁ hj
  have ambient := row C W _ _ _ _ _ h ht
  unfold SpreadMassOrbit.test
  simp only [expand]
  ipra_rw* [raw_at,times_at] using [SpreadMassTransports.subst_transports]
  refine .andI src.andE₁ (.andI ?_ (column C W _ _ _ _ _ hK src ambient.andE₂))
  exact (show Γ ⊢[PRAAx] _ ≐ K*(inst2 C.ambient t x*inst2 C.ambientOrder t x) from by ipra_ring).eqTrans ((congrMul (.eqRefl _) (ambient.andE₁.eqTrans src.andE₂.eqSymm)).eqTrans
    (mul_assoc _ _ _).eqSymm)

theorem covered (C : Classes) (W : PTm 2) (t J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] marks C W t J K x) :
    Γ ⊢[PRAAx] SpreadMassFibers.covers (expand C W).tag (inst2 (expand C W).marks t (pairT K x))
      J (pairT t (pairT K x)) := by
  simp only [expand]
  ipra_rw [times_at] using [SpreadMassFibers.subst_covers]
  ipra_enter [hP] with [hK,h] using [subst_marks]
  ipra_rw [labels_at]
  exact (live C W _ _ _ _ _ hK h hP).andE₂.andE₁

theorem valid (C : Classes) (W : PTm 2) (N J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] ready C W N J K x) :
    Γ ⊢[PRAAx] SpreadMassOrbit.valid (expand C W) N J (pairT K x) := by
  refine .andI ?_ ?_
  · ipra_enter [ht] with [hK,h] using [subst_ready,SpreadMassFibers.subst_covers]
    exact covered C W _ _ _ _ hK (row C W _ _ _ _ _ h ht).andE₂
  · ipra_enter [hj] with [hK,h] using [subst_ready,SpreadMassOrbit.subst_casesAt]
    ipra_enter [ht] with [hK,h,hj] using [subst_ready,SpreadMassOrbit.subst_test]
    exact test C W _ _ _ _ _ _ hK h ht hj

#print axioms valid

#print axioms test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTransports
