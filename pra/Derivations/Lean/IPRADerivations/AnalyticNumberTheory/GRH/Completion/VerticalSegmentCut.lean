import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentMargin

/-!
# The margin from the start of the real segment to a point above it

The composition of `RealSegmentCut.real_segment_margin_explicit` (along the real mesh
`meshPoint J S₀ a₀` from its first point to the index `j₀`) with
`VerticalSegmentMargin.vertical_margin_of_real` (up the vertical mesh `vertPoint J S a₁` whose
foot is that point). The two legs have their own constants:

* real leg: start margin `a/D₀` at `meshPoint J S₀ a₀ (0, x)`, the one-sided bound `Gr/S₀`,
  `S₀ = 2·t₀·(Gr+1)`, `512·M^(count q + 1)·D₀·4^(Gr+1) ≤ t₀`, `Nm₀ ≤ S₀`, the constant `Br` and
  the precision `Ekr`, and `RealSegmentMargin.positivitySchema` on the real mesh;
* vertical leg: start denominator `footDen D₀ Gr = D₀·2·4^(Gr+1)`, the bound `G ≥ N/Dn` of the
  modulus of the root sum, `S = 2·t·(G+1) = S₀·m`, `a₁ = (a₀ ∸ j₀)·m`,
  `512·(U·(M^(count q + 1)·D₀·2·4^(Gr+1)·4^(U·(G+1)))) ≤ t`, `Nm ≤ U·S`, the `room`, the constant
  `B` and the precision `Ek`, and `VerticalSegmentSchema.twoSidedSchema` on the vertical mesh.

* `real_vertical_margin`: for every `j ≤ Nm`,

      `|P(vertPoint J S a₁ (j, x))| ≥ a/(D₀·2·4^(Gr+1)·2·4^(U·(G+1)))`.

The same composition with `mirror_margin_of_real` gives the mesh going down; it is not stated
here.

Not proved here: every hypothesis of the two legs (see `RealSegmentCut` and
`VerticalSegmentMargin`); in particular the two schemas, the start margin, the `room` and the
two equations of the foot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentCut

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open RealSegmentChoice (choice_factor_positive choice_mesh_positive)
open RealSegmentCut (real_segment_margin_explicit)
open VerticalSegmentMesh (vertPoint)
open VerticalSegmentSchema (twoSidedSchema)
open VerticalSegmentMargin (footDen vertical_margin_of_real)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The margin of the product of all tables at the points above a point of the real segment**,
from the start margin on the real axis, the one-sided bound on the real mesh and the two-sided
bound on the vertical mesh. -/
theorem real_vertical_margin
    (q J k kp a D0 Gr Br Ekr S0 a0 Gn B Ek S a1 : PTm 1)
    (Nm0 x j0 t0 Nm j t U d N Dn m : PTm n)
    -- common
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k x))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q x) (inst1 J x) (inst1 kp x) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D0 x)) (ha : Γ ⊢[PRAAx] le one (inst1 a x))
    -- the real leg
    (hj0 : Γ ⊢[PRAAx] le j0 Nm0)
    (hEkr : Γ ⊢[PRAAx] le one (inst1 Ekr x)) (hBr : Γ ⊢[PRAAx] le one (inst1 Br x))
    (eS0 : Γ ⊢[PRAAx] inst1 S0 x ≐ two*(t0*succ (inst1 Gr x)))
    (ht0 : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x)))) t0)
    (hNmS0 : Γ ⊢[PRAAx] le Nm0 (inst1 S0 x))
    (cut : Γ ⊢[PRAAx] le (inst1 S0 x+two*Nm0) (two*inst1 a0 x))
    (hr0 : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S0 x))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (meshPoint J S0 a0) zero x)) (inst1 a x) (inst1 D0 x))
    (hEkr1 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 k x))))
    (hEkr2 : Γ ⊢[PRAAx] le (inst1 Ekr x) (unit (succ (inst1 kp x))))
    (hBfloor0 : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 Br x))
    (small0 : Γ ⊢[PRAAx] le (two*inst1 Br x) (inst1 Ekr x))
    (hEkN0 : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J Br) x)
      (inst1 Ekr x))
    (pos0 : Γ ⊢[PRAAx] positivitySchema (meshPoint J S0 a0)
      (closedNum a D0 (transferNum (succ (count q)) one S0 (closeNum (num 8) q J Br) Ekr Gr S0)
        (transferDen S0 Ekr S0) (num 8) one S0 (pw (charCap q J) (succ (count q))))
      (closedDen D0 (transferDen S0 Ekr S0) S0) q J k kp (radiusPoint one (inst1 S0 x))
      (inst1 Gr x) (inst1 S0 x) Nm0 x)
    -- the vertical leg
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x)) (hB : Γ ⊢[PRAAx] le one (inst1 B x))
    (hU : Γ ⊢[PRAAx] le one U)
    (eS : Γ ⊢[PRAAx] inst1 S x ≐ two*(t*succ (inst1 Gn x)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(U*(pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*
        (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x))))*
        pw two (two*(U*succ (inst1 Gn x)))))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (U*inst1 S x))
    (ed : Γ ⊢[PRAAx] two*inst1 a1 x ≐ inst1 S x+d)
    (hr : Γ ⊢[PRAAx] le (inst1 a1 x) (num 4*inst1 S x))
    (room : Γ ⊢[PRAAx] le (num 4*(Nm*Nm)+d*d+two*(d*inst1 S x))
      (num 4*(d*(inst1 S x*anchor (inst1 J x)))))
    (hm : Γ ⊢[PRAAx] le one m)
    (eSm : Γ ⊢[PRAAx] inst1 S x ≐ inst1 S0 x*m)
    (ea : Γ ⊢[PRAAx] inst1 a1 x ≐ monus (inst1 a0 x) j0*m)
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 k x))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek x) (unit (succ (inst1 kp x))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))*
        pw (charCap (inst1 q x) (inst1 J x)) (count (inst1 q x)))
      (inst1 B x))
    (small : Γ ⊢[PRAAx] le (two*inst1 B x) (inst1 Ek x))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q x))*inst1 (closeNum (num 8) q J B) x)
      (inst1 Ek x))
    (hDn : Γ ⊢[PRAAx] le one Dn) (hN : Γ ⊢[PRAAx] le N (inst1 Gn x*Dn))
    (bounds : Γ ⊢[PRAAx] twoSidedSchema (vertPoint J S a1)
      (closedNum a (footDen D0 Gr)
        (transferNum (succ (count q)) one S (closeNum (num 8) q J B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q J) (succ (count q))))
      (closedDen (footDen D0 Gr) (transferDen S Ek S) S) q J k kp N Dn Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
        (inst2 (vertPoint J S a1) j x)) (inst1 a x)
      (inst1 D0 x*(two*pw two (two*succ (inst1 Gr x)))*
        (two*pw two (two*(U*succ (inst1 Gn x))))) := by
  have hX : Γ ⊢[PRAAx] le one
      (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))*inst1 D0 x*
        pw two (two*succ (inst1 Gr x))) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (pw_one_le (cap_positive (inst1 q x) (inst1 J x)) _) hD)
      (pw_one_le Common.one_le_two _)
  have hS0 : Γ ⊢[PRAAx] le one (inst1 S0 x) :=
    choice_mesh_positive (inst1 Gr x) (inst1 S0 x) t0 eS0 (choice_factor_positive _ t0 hX ht0)
  exact vertical_margin_of_real q J k kp a D0 Gr Gn B Ek S a1 S0 a0 Nm x j t U d N Dn j0 m hj hq
    hk hsp hD hEk hB ha hU eS ht hNmS ed hr room hS0 hm eSm ea
    (real_segment_margin_explicit q J k kp a D0 Gr Br Ekr S0 a0 Nm0 x j0 t0 hj0 hq hk hsp hD hEkr
      hBr ha eS0 ht0 hNmS0 cut hr0 start hEkr1 hEkr2 hBfloor0 small0 hEkN0 pos0)
    hEk1 hEk2 hBfloor small hEkN hDn hN bounds

#print axioms real_vertical_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentCut
