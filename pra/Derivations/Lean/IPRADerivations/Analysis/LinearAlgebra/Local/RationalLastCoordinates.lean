import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdaptedBasis

/-! # Integral coordinates of adapted columns

The last block of a second splitting of the kernel still has integral
coordinates in the original column family. No independence is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted

open_ipra
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (sectionOf subst_sectionOf subst_rank)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_contains (F b W a m : PTm n) :
    let c := choose F W b a m
    Γ ⊢[PRAAx] integerRect (head (matMul F W b a m) b m) m c.p ⋏
      matEq (matMul W (head (matMul F W b a m) b m) a m c.p) c.first a c.p :=
  .andI (construct (matMul F W b a m) b m).andE₂.andE₁ (matEq_refl _ _ _)

theorem last_contains (F b W a m : PTm n) :
    let c := choose F W b a m
    Γ ⊢[PRAAx] integerRect (sectionOf (matMul F W b a m) b m) m c.q ⋏
      matEq (matMul W (sectionOf (matMul F W b a m) b m) a m c.q) c.last a c.q :=
  .andI (construct (matMul F W b a m) b m).andE₂.andE₂.andE₁ (matEq_refl _ _ _)

def extraCoords (F G b e W a m : PTm n) :=
  let c := choose F W b a m
  let d := choose G c.first e a c.p
  matMul (head (matMul F W b a m) b m) (sectionOf (matMul G c.first e a c.p) e c.p) m c.p d.q

ipra_subst extraCoords [choose,subst_matMul,subst_head,subst_nullity,subst_sectionOf,subst_rank]

theorem extra_contains (F G b e W a m : PTm n) :
    let c := choose F W b a m
    let d := choose G c.first e a c.p
    Γ ⊢[PRAAx] integerRect (extraCoords F G b e W a m) m d.q ⋏
      matEq (matMul W (extraCoords F G b e W a m) a m d.q) d.last a d.q := by
  intro c d
  have h := first_contains (Γ := Γ) F b W a m
  have k := last_contains (Γ := Γ) G e c.first a c.p
  exact .andI (integer_mul h.andE₁ k.andE₁)
    (matEq_symm (matMul_assoc W _ _ a m c.p d.q))

#print axioms first_contains
#print axioms last_contains
#print axioms extra_contains

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting.Adapted
