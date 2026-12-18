import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKernelTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetStages

/-! # Certify a lower-right block without supplying height programs

The only power count supplied separately is the size of the initial
kernel. At the last stage, the profile need only identify the weight
when the full kernel count equals Q^r. The intermediate heights and
the required final exponent are computed by counting occupied cosets. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (height liftHeight history_power alternatingProduct subst_height subst_alternatingProduct)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (lifts liftData subst_liftData cosetSteps coset_history coset_kernel_steps subst_size
   subst_cosetSteps)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p N i S T d z b K y w u v X r : PTm n} {f : ZB} {A V W C R P D G F : PTm 2}

def lastWeight (f : ZB) (A V C : PTm 2) (p N i S T d K z y X r : PTm n) :=
  pw (pw p d) r ≐
    height (lifts A V C) K (liftData p i d (monus N i) (pw p d) y) X ⟶
  ZT.eq ((raw f).val (blockCode p N i S T X) (rawData p N z))
    (alternatingProduct (pw p d) (pred r))

def lastRow (f : ZB) (A V C : PTm 2) (p N i S T d K z y X : PTm n) :=
  Fm.all (lastWeight f A V C (Syn.shift p) (Syn.shift N) (Syn.shift i) (Syn.shift S)
    (Syn.shift T) (Syn.shift d) (Syn.shift K) (Syn.shift z) (Syn.shift y) (Syn.shift X) (var 0))

def lastProfile (f : ZB) (A V C : PTm 2) (p N i S T d K z y : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (Syn.shift i)) (monus (Syn.shift N) (Syn.shift i))) ⟶
    lastRow f A V C (Syn.shift p) (Syn.shift N) (Syn.shift i) (Syn.shift S)
      (Syn.shift T) (Syn.shift d) (Syn.shift K) (Syn.shift z) (Syn.shift y) (var 0))

ipra_subst lastWeight [subst_height,subst_liftData,ZT.subst_eq,ZB.subst_val,subst_blockCode,
  subst_rawData,subst_alternatingProduct]
ipra_subst lastRow [Syn.shift_subst,Syn.subst_shift,subst_lastWeight]
ipra_subst lastProfile [Syn.shift_subst,Syn.subst_shift,subst_lastRow]

theorem lastProfile_at (h : Γ ⊢[PRAAx] lastProfile f A V C p N i S T d K z y)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p i) (monus N i)))
    (e : Γ ⊢[PRAAx] pw (pw p d) r ≐
      height (lifts A V C) K (liftData p i d (monus N i) (pw p d) y) X) :
    Γ ⊢[PRAAx] ZT.eq ((raw f).val (blockCode p N i S T X) (rawData p N z))
      (alternatingProduct (pw p d) (pred r)) := by
  have a : Γ ⊢[PRAAx] lastRow f A V C p N i S T d K z y X := by
    unfold lastProfile at h
    ipra_elim h at X with [hx] using [subst_lastRow]
  have b : Γ ⊢[PRAAx] lastWeight f A V C p N i S T d K z y X r := by
    unfold lastRow at a
    ipra_elim a at r using [subst_lastWeight]
  exact b.impE e

theorem blockCase_of_cosets (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] cosetSteps A V W C R P D G F p i d (monus N i) (pw p d) b K y w u v)
    (e : Γ ⊢[PRAAx] lastProfile f A V C p N i S T d K z y) :
    Γ ⊢[PRAAx] blockCase f (liftHeight (lifts A W C)) A V W C R p N i S T d z := by
  have hq := pw_one_le (le_trans Common.one_le_two hp) d
  refine blockCase_of_kernel hk (coset_kernel_steps hq hb h) ?_
  unfold blockHeights
  ipra_enter [hx] with [hq,h,e] using [subst_cosetSteps,subst_lastProfile,subst_liftData]
  have a := coset_history hq h
  exact lastProfile_at e hx (history_power hq a (le_refl _) hx)

#print axioms blockCase_of_cosets

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
