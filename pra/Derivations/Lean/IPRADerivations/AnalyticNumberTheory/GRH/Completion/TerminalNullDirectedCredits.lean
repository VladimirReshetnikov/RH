import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredit
import IPRADerivations.Foundations.SeparableMatrixBound

/-! # The two factorial adjustments in a directed matrix

The unmarked and marked rows use the same residue orders. In each
column only the surviving singleton counts depend on the marks. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SeparableMatrixBound (byColumns subst_byColumns)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def heightParams (A W m B H : PTm k) := pairT (pairT A W) (pairT m (pairT B H))

def stageHeightBody : PTm 2 :=
  let a := fstT (var 1)
  let z := sndT (var 1)
  siteHeight (fstT a) (sndT a) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def stageHeight (A W m B H Q : PTm k) :=
  ap2 (sumF stageHeightBody) Q (heightParams A W m B H)

ipra_subst [heightParams,stageHeight]

theorem stage_height_at (A W m B H s : PTm k) :
    Γ ⊢[PRAAx] inst2 stageHeightBody s (heightParams A W m B H) ≐ siteHeight A W m B H s := by
  ipra_eval [stageHeightBody,heightParams,subst_siteHeight]

def creditParams (d p N M A W m B H R E : PTm k) :=
  pairT (pairT (pairT d p) (pairT N M)) (pairT (heightParams A W m B H) (pairT R E))

ipra_subst creditParams [subst_heightParams]

def creditMatrix (extra : Bool) : PTm 3 :=
  let x := fstT (var 2)
  let y := fstT (sndT (var 2))
  let z := sndT (sndT (var 2))
  let p := sndT (fstT x)
  let M := sndT (sndT x)
  let A := fstT (fstT y)
  let W := sndT (fstT y)
  let m := fstT (sndT y)
  let B := fstT (sndT (sndT y))
  let H := sndT (sndT (sndT y))
  let e := entry (sndT z) (var 1)
  let t := entry (entry (fstT z) (var 1)) (var 0)
  credit (fstT (fstT x)) p e (fstT (sndT x))
    (if extra then surcharge (pw p e) M A W m B H (var 0) t else saving (pw p e) M A W (var 0) t)

theorem credit_matrix_at (extra : Bool) (d p N M A W m B H R E s a : PTm k) :
    let e := entry E a
    let t := entry (entry R a) s
    Γ ⊢[PRAAx] inst2 (colB (creditMatrix extra)) s (pairT a (creditParams d p N M A W m B H R E)) ≐
      credit d p e N (if extra then surcharge (pw p e) M A W m B H s t else saving (pw p e) M A W s t) := by
  dsimp only
  rw [inst2_colB]
  cases extra <;>
    ipra_eval [creditMatrix,creditParams,heightParams,subst_credit,subst_surcharge,subst_saving,
      subst_entry,pw,subst_ap2]

def totalCredit (extra : Bool) (Q r y : PTm k) := byColumns (creditMatrix extra) Q r y
ipra_subst totalCredit [subst_byColumns]

#print axioms stage_height_at
#print axioms credit_matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
