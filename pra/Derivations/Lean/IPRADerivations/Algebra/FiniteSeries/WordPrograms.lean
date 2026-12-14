import IPRADerivations.Algebra.FiniteSeries.WordFamily
import IPRADerivations.Algebra.FiniteSeries.WordPowers
import IPRADerivations.Foundations.FamilyComposition

/-! # Pack and dilate a family of coefficient tables indexed by exponent words -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.FamilyComposition

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def packProgram : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  wordTable (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def dilateProgram : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  wordDilation (fstT c) (sndT c) (fstT a) (sndT a) (sndT b)
    (wordTable (fstT a) (sndT a) (fstT c) (sndT c) (var 0))

def packData (d U q F x : PTm n) := pairT (pairT (pairT d U) (pairT q F)) x
omit [Coefficients] in
ipra_subst packData

def dilateData (d U q F p x : PTm n) := pairT (wordTableData d U q F p) x
omit [Coefficients] in
ipra_subst dilateData [subst_wordTableData]

theorem pack_program_at (d U q F A : PTm n) :
    Γ ⊢[PRAAx] inst2 packProgram A (pairT (pairT d U) (pairT q F)) ≐ wordTable d U q F A := by
  ipra_eval [packProgram,subst_wordTable]

theorem dilate_program_at (d U q F p A : PTm n) :
    Γ ⊢[PRAAx] inst2 dilateProgram A (wordTableData d U q F p) ≐
      wordDilation q F d U p (wordTable d U q F A) := by
  ipra_eval [dilateProgram,wordTableData,subst_wordDilation,subst_wordTable]

theorem pack_map_at (f : PTm 2) (d U q F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapFamily packProgram f) i (packData d U q F x) ≐
      wordTable d U q F (inst2 f i x) :=
  (map_family_at _ _ _ _ _).eqTrans (pack_program_at _ _ _ _ _)

theorem dilate_map_at (f : PTm 2) (d U q F p x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapFamily dilateProgram f) i (dilateData d U q F p x) ≐
      wordDilation q F d U p (wordTable d U q F (inst2 f i x)) :=
  (map_family_at _ _ _ _ _).eqTrans (dilate_program_at _ _ _ _ _ _)

#print axioms pack_program_at
#print axioms dilate_program_at
#print axioms pack_map_at
#print axioms dilate_map_at

end LeanProofs.IPRA.Algebra.FiniteSeries
