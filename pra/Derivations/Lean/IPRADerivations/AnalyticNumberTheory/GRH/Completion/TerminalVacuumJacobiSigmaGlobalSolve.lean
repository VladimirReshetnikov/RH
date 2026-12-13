import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalSpan

/-! Solve for the two original coefficients at arbitrary separated nodes. Agreement at those nodes forces equality of the coefficients even across different name families. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSolve

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF negativeF negativeData)
open GaussianNameReciprocal (nameF nameData name_fast product_one)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name diagonal skew)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaGlobalKernel (height classify)
open TerminalVacuumJacobiSigmaGlobalCardinals (first second inverse cardF cardinals nodes reciprocal)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaGlobalLagrange (value valueF reconstruction regular reproduce)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaKernel (square square_name right_zero)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernelAddition (interpolation interpolate)
open TerminalVacuumJacobiSigmaGlobalLagrange (evaluate)
open TerminalVacuumJacobiSigmaKernelInterpolate (at_origin at_half)
open TerminalVacuumJacobiSigmaGlobalReproduction (recover)
open TerminalVacuumJacobiSigmaGlobalSpan (expand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def solution (f g : PR 2) (U V B d H : PTm n) (a b x y : ZT n) :=
  let W := value f g U V B d H a b x y
  let F := valueF f g
  let P := W o o
  let Q := W (halfPoint B) o
  let L := linear F F P Q B d H
  pointCN F P ⋏ pointCN F Q ⋏
    crossEquivalent (linearF F F) f (L a b) U ⋏ crossEquivalent (linearF F F) g (L x y) V

theorem solve (f g : PR 2) (U V B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] solution f g U V B d H a b x y := by
  have p := regular f g U V B d H a b x y o o hU hV hB hd hn
  have q := regular f g U V B d H a b x y (halfPoint B) o hU hV hB hd hn
  have e := evaluate f g U V B d H a b x y hU hV hB hd hn
  have s (r t : ZT n) := expand f g U V B d H a b x y r t hU hV hB hd hn
  exact .andI p (.andI q (.andI
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (s a b)) e.andE₁)
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (s x y)) e.andE₂)))

theorem unique (f g p q : PR 2) (U V P Q B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hP : Γ ⊢[PRAAx] pointCN p P) (hQ : Γ ⊢[PRAAx] pointCN q Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y))
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF f g) (linearF p q)
      (linear f g U V B d H a b) (linear p q P Q B d H a b))
    (hx : Γ ⊢[PRAAx] crossEquivalent (linearF f g) (linearF p q)
      (linear f g U V B d H x y) (linear p q P Q B d H x y)) :
    Γ ⊢[PRAAx] crossEquivalent f p U P ⋏ crossEquivalent g q V Q := by
  have eq (r s : ZT n) : Γ ⊢[PRAAx] crossEquivalent (linearF f g) (linearF p q)
      (linear f g U V B d H r s) (linear p q P Q B d H r s) := by
    have h := cardinals B d H a b x y r s hB hd hn
    have l := recover f g U V B d H a b x y r s hU hV hB hd hn
    have m := recover p q P Q B d H a b x y r s hP hQ hB hd hn
    exact cross_trans _ _ _ _ _ _ l (cross_trans _ _ _ _ _ _
      (NameTactics.add_cross (NameTactics.multiply_cross ha h.andE₁)
        (NameTactics.multiply_cross hx h.andE₂)) (cross_symm _ _ _ _ m))
  exact .andI
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (at_origin f g U V B d H hU hV hB hd))
      (cross_trans _ _ _ _ _ _ (eq o o) (at_origin p q P Q B d H hP hQ hB hd)))
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (at_half f g U V B d H hU hV hB hd))
      (cross_trans _ _ _ _ _ _ (eq (halfPoint B) o) (at_half p q P Q B d H hP hQ hB hd)))

#print axioms solve
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSolve
