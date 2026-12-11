import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTubeZone
import IPRADerivations.Core.EvalTactics

/-! Compute the contour cover by filtering the actual occurrence
list. The compressed length is the number of entries in the fixed
zone. No enumeration of the later contour nodes is involved. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCompact

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_rank rank_lt_size)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RHContourTubeZone (zone listed includeRoot cover subst_zone)
open TubeMarksSearch (rightTube)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test : BFm 2 :=
  let J : PTm 2 := var 0
  let r : PTm 2 := var 1
  let D := rawDen r
  .and (.le (num 15*D+num 32*realNegative r) (num 32*realPositive J r))
    (.and (.le (num 32*realPositive J r) (num 65*D+num 32*realNegative r))
      (.and (.le (imagNegative r) ((J+num 6)*D+imagPositive r))
        (.le (imagPositive r) ((J+num 6)*D+imagNegative r))))

def inside (J r : PTm n) := bit test ![J,r]

@[simp] theorem subst_inside {m : ℕ} (σ : Fin n → PTm m) (J r : PTm n) :
    Syn.subst σ (inside J r) = inside (Syn.subst σ J) (Syn.subst σ r) := by
  rw [inside,bit_subst,inside]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem read (J r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (inside J r ≐ one) (zone J r) := by
  have e : formula test = zone (var 0) (var 1) := rfl
  have h := bounded_reflection (Γ := Γ) test ![J,r]
  rwa [e,subst_zone] at h

def mask : PTm 2 := inside (fstT (var 1)) (entry (sndT (var 1)) (var 0))
def count (J R i : PTm n) := rank mask i (pairT J R)
def size (J R : PTm n) := count J R (length R)
def row : PTm 2 :=
  entry (sndT (var 1)) (sel mask (var 0) (length (sndT (var 1))) (var 1))
def compact (J R : PTm n) := sequence row (size J R) (pairT J R)

ipra_subst count [rank]
ipra_subst size
ipra_subst compact

theorem mask_at (J R i : PTm n) :
    Γ ⊢[PRAAx] inst2 mask i (pairT J R) ≐ inside J (entry R i) := by
  ipra_eval [mask]

theorem length_eq (J R : PTm n) :
    Γ ⊢[PRAAx] length (compact J R) ≐ size J R := sequence_length _ _ _

theorem row_at (J R j : PTm n) :
    Γ ⊢[PRAAx] inst2 row j (pairT J R) ≐ entry R (sel mask j (length R) (pairT J R)) := by
  ipra_eval [row,sel]

theorem kept (J R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hz : Γ ⊢[PRAAx] zone J (entry R i)) :
    Γ ⊢[PRAAx] lt (count J R i) (length (compact J R)) ⋏
      entry (compact J R) (count J R i) ≐ entry R i := by
  have hit := (mask_at J R i).eqTrans ((read J (entry R i)).iffMpr hz)
  have good : Γ ⊢[PRAAx] neg (inst2 mask i (pairT J R) ≐ zero) :=
    .impI (Foundations.BoundedReflection.one_ne_zero _ (hit.wk.eqSymm.eqTrans Prf.hyp0))
  have lt := rank_lt_size mask hi good
  have eq := sel_rank mask hi good
  exact .andI (lt_congr (.eqRefl _) (length_eq J R).eqSymm lt)
    ((sequence_decode row (x := pairT J R) lt).eqTrans ((row_at _ _ _).eqTrans
      (entry_congr (.eqRefl _) eq)))

theorem member (J R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hz : Γ ⊢[PRAAx] zone J (entry R i)) :
    Γ ⊢[PRAAx] listed (compact J R) (entry R i) := by
  refine .exI (count J R i) ?_
  simpa [Syn.inst_zero,Syn.subst_inst_shift] using kept J R i hi hz

def right (J S R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    zone (Syn.shift J) (entry (Syn.shift R) (var 0)) ⟶
    rightTube (Syn.shift J) (Syn.shift S) one (entry (Syn.shift R) (var 0)))
ipra_subst right [Syn.shift_subst,Syn.subst_shift]

theorem covers (J S R : PTm n) (hr : Γ ⊢[PRAAx] right J S R) :
    Γ ⊢[PRAAx] cover J S (compact J R) R := by
  unfold cover includeRoot
  ipra_enter [hi,hz]
  exact .andI ((hr.allOpen.wk.wk.impE hi).impE hz) (member _ _ _ hi hz)

#print axioms read
#print axioms length_eq
#print axioms kept
#print axioms covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCompact
