import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockLeftInverse

/-! # Adapting a column family to one system of homogeneous equations -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalIntegralBlocks (integerRect integer_hcat)
open RationalIntegralProjection (rank sectionOf)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

/-- Two blocks and the integral changes of coordinates to and from them. -/
structure Adapted (n : ℕ) where
  first : PTm n
  last : PTm n
  p : PTm n
  q : PTm n
  toOld : PTm n
  toNew : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Adapted

def columns (c : Adapted n) (a : PTm n) := hcatMat c.first c.last a c.p c.q

def valid (c : Adapted n) (F W b a m : PTm n) :=
  m ≐ c.p+c.q ⋏ matEq (matMul F c.first b a c.p) (zeroMat b c.p) b c.p ⋏
  integerRect c.toOld m (c.p+c.q) ⋏ integerRect c.toNew (c.p+c.q) m ⋏
  matEq (matMul W c.toOld a m (c.p+c.q)) (c.columns a) a (c.p+c.q) ⋏
  matEq (matMul (c.columns a) c.toNew a (c.p+c.q) m) W a m

def choose (F W b a m : PTm n) : Adapted n :=
  let P := matMul F W b a m
  let p := nullity P b m
  let q := rank P b m
  let H := sectionOf P b m
  let K := head P b m
  ⟨matMul W K a m p, matMul W H a m q, p, q, hcatMat K H m p q,
    vcatMat (coords P b m) (RationalIntegralProjection.map P b m) p q m⟩

variable {P K H A B D b a m p q W L F : PTm n}

theorem of_split (h : Γ ⊢[PRAAx] splitting P K H A B D b m p q)
    (fac : Γ ⊢[PRAAx] matEq (matMul F W b a m) P b m)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m) :
    let c : Adapted n := ⟨matMul W K a m p, matMul W H a m q, p, q,
      hcatMat K H m p q, vcatMat A B p q m⟩
    Γ ⊢[PRAAx] c.valid F W b a m := by
  have back := (adapted h inv).andE₂
  have int := integer_hcat h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  exact .andI h.andE₁ (.andI (adapted_kernel h fac) (.andI int (.andI back.andE₂
    (.andI (matMul_hcat_right W K H a m p q) back.andE₁))))

theorem build (F b : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m) :
    Γ ⊢[PRAAx] (choose F W b a m).valid F W b a m :=
  of_split (construct (matMul F W b a m) b m) (matEq_refl _ b m) inv

theorem first_inverse (F b : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m) :
    let c := choose F W b a m
    Γ ⊢[PRAAx] matEq (matMul (subMat (matMul c.toNew L (c.p+c.q) m a) zero zero c.p a)
      c.first c.p a c.p) (identityMat c.p) c.p c.p := by
  have full := (adapted (construct (matMul F W b a m) b m) inv).andE₁
  exact RationalBlockLeftInverse.prefix_inverse _ _ _ _ _ _ full

end Adapted

#print axioms Adapted.build
#print axioms Adapted.first_inverse

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
