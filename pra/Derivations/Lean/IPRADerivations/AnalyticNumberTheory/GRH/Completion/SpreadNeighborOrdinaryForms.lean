import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSquareScale

/-! Read unscaled trace forms at the very same representatives
used for compact marked classes. No new quotient is taken when
passing to the unscaled congruence count. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul canonical canonical_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborSquareShell (trace)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborShellCheck (rowTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marked (A : Program) (Z : Family) : Program :=
  {A with params := {A.params with targets := Z.storedTargets}}

def ordinaryForms (A : Program) (Z : Family) : PTm 2 :=
  let u := sndT (var 1)
  let y := sndT u
  inst2 Z.ordinary (var 0) (pairT (A.reprAt (fstT u) y) y)

def unscaled (A : Program) (Z : Family) : Program :=
  { A.compact with
    base := {A.compact.base with forms := A.ordinaryForms Z}
    params := {A.compact.params with targets := Z.normTargets} }

theorem ordinary_forms_at (A : Program) (Z : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] trace (A.ordinaryForms Z) j (pairT t y) ≐
      inst2 Z.ordinary j (pairT (A.reprAt t y) y) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT zero (pairT t y)] (A.ordinaryForms Z) ≐ _
  simp only [ordinaryForms,subst_inst2,subst_pairT,subst_reprAt,subst_sndT,subst_fstT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair,fst_pair] using [subst_inst2,subst_reprAt]

theorem ambient_price (A : Program) (Z : Family) (hf : A.base.forms = Z.forms) (j t y : PTm n) :
    Γ ⊢[PRAAx] scaled (trace A.forms j (pairT t y)) (trace (A.ordinaryForms Z) j (pairT t y))
      (signed (Z.price y) zero) (inst1 Z.size y) := by
  have e := A.ambient_at j t y (Γ := Γ)
  rw [hf] at e
  unfold trace
  ipra_rw [e] using [subst_scaled]
  have r := A.ordinary_forms_at Z j t y (Γ := Γ)
  unfold trace at r
  ipra_rw [r] using [subst_scaled]
  exact Z.scaled_at _ _ _

theorem target_price (A : Program) (Z : Family) (hv : A.params.targets = Z.storedTargets)
    (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 A.target j (pairT t y) ≐
      qmul (signed (Z.price y) zero) (inst2 Z.normTargets j (pairT t y)) := by
  have e := A.target_at j t y (Γ := Γ)
  rw [hv] at e
  exact e.eqTrans ((Z.stored_at _ _ _).eqTrans (qmul_congr (.eqRefl _) (Z.norm_at _ _ _).eqSymm))

theorem unscaled_row (A : Program) (Z : Family) (hf : A.base.forms = Z.forms)
    (hv : A.params.targets = Z.storedTargets) (j t y X : PTm n)
    (hn : Γ ⊢[PRAAx] lt zero (inst1 Z.size y)) :
    Γ ⊢[PRAAx] rowTest A.forms A.target j (inst1 Z.size y) X (pairT t y) ≐
      rowTest (A.ordinaryForms Z) Z.normTargets j (inst1 Z.size y) X (pairT t y) :=
  SpreadNeighborBox.miss_pull X (Z.price_positive y) hn (A.ambient_price Z hf j t y)
    (A.target_price Z hv j t y) (canonical_congr (Z.norm_at j t y) (Z.norm_canonical j y))

#print axioms unscaled_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
