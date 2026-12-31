import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotTable
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOneFactorReading

/-! # One isometry with prescribed actions at all selected rows

The product is built once. Its proof of isometry does not require
a row. Every row seeing exactly one projector reads the prescribed
small matrix at that position. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (fixesRows subst_fixesRows intertwinesAt subst_intertwinesAt
  oneFactor one_factor_reading)
open RationalSplitColumn (readRow subst_readRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S A V : PTm 2} {p E a C m h N s y L j i : PTm n}

theorem slot_table_isometry (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (d : Γ ⊢[PRAAx] slotData S A V p E a C m h N s y) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (slotTable S A V p E C m h N s y) := by
  refine local_isometry_product (slotRows S A V) slotSize N (slotArgs p E C m h s y)
    hp b (slot_size _ _ _ _ _ _ _) ?_
  ipra_enter [hi] with [hp,b,d] using [subst_prime,subst_traceBasis,subst_slotData,
    subst_localIsometry,subst_inst2,subst_slotArgs]
  have q := slot_data_at d hi
  ipra_rw [slot_row] using [subst_localIsometry]
  exact lift_isometry hp b q.andE₁ q.andE₂.andE₂

theorem slot_factor_at (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (d : Γ ⊢[PRAAx] slotData S A V p E a C m h N s y)
    (r : Γ ⊢[PRAAx] slotReads S p E C h N s L j) (hi : Γ ⊢[PRAAx] lt i N) :
    let B := inst2 (slotRows S A V) i (slotArgs p E C m h s y)
    let W := readRow m h L
    Γ ⊢[PRAAx] integralRect p B (m*h) (m*h) ⋏
      (i ≐ j ⟶ intertwinesAt p one W (inst2 A j y) B m (m*h)) ⋏
      (neg (i ≐ j) ⟶ fixesRows p one W m B (m*h)) := by
  dsimp only
  ipra_rw [slot_row] using [subst_integralRect,subst_intertwinesAt,subst_fixesRows]
  ipra_obtain ⟨u,_,f⟩ := slot_data_at d hi
  have act := slot_reads_at r hi
  refine .andI (lift_isometry hp b u f).andE₂ (.andI ?_ ?_)
  · ipra_enter [eq] with [hp,b,u,f,act]
    ipra_rw [eqb_of_eq eq] at act using [subst_slotOn]
    ipra_rw [← eq] using [subst_intertwinesAt,subst_inst2,subst_slotLift]
    exact lift_hit hp b u f act
  ipra_enter [ne] with [hp,b,u,f,act]
  ipra_rw [eqb_of_ne ne] at act using [subst_slotOn]
  exact lift_miss hp b u f act

theorem slot_table_read (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (d : Γ ⊢[PRAAx] slotData S A V p E a C m h N s y)
    (r : Γ ⊢[PRAAx] slotReads S p E C h N s L j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] intertwinesAt p one (readRow m h L) (inst2 A j y)
      (slotTable S A V p E C m h N s y) m (m*h) := by
  have terms : Γ ⊢[PRAAx] oneFactor (slotRows S A V) slotSize p one (readRow m h L)
      (inst2 A j y) m j N (slotArgs p E C m h s y) := by
    dsimp only [oneFactor]
    ipra_enter [hi] with [hp,b,d,r] using [subst_prime,subst_traceBasis,subst_slotData,
      subst_slotReads,subst_integralRect,subst_intertwinesAt,subst_fixesRows,
      subst_readRow,subst_inst2,subst_inst1,subst_slotArgs]
    ipra_rw [slot_size] using [subst_integralRect,subst_intertwinesAt,subst_fixesRows]
    exact slot_factor_at hp b d r hi
  have e := one_factor_reading _ _ _ _ hp (slot_data_at d hj).andE₂.andE₁ hj terms
  ipra_rw [slot_size] at e using [subst_intertwinesAt]
  exact e

#print axioms slot_table_isometry
#print axioms slot_factor_at
#print axioms slot_table_read

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
