import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalReproduction

/-! Arbitrary-node Lagrange interpolants belong to the degree-two span. Their coefficients are the two samples at the origin and the fixed half period. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSpan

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem first_column (B d H : PTm n) (a b x y r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    let C := first B d H a b x y
    Γ ⊢[PRAAx] crossEquivalent cardF (linearF cardF cardF) (C r s)
      (linear cardF cardF (C o o) (C (halfPoint B) o) B d H r s) := by
  intro C
  let t := halfPoint B
  have e := interpolate B d H r s x y hB hd
  unfold interpolation at e
  have hi := (reciprocal B d H a b x y hB hd hn).andE₁
  ipra_name_ring with [hi,origin_name B d H r s hB hd,half_name B d H r s hB hd,
    kernel_name B d H o o x y hB hd,kernel_name B d H t o x y hB hd,
    skew B d H r s x y hB hd,skew B d H o o x y hB hd,skew B d H t o x y hB hd,e]
    using [linearF,linear,cardF,first]

theorem second_column (B d H : PTm n) (a b x y r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    let C := second B d H a b x y
    Γ ⊢[PRAAx] crossEquivalent cardF (linearF cardF cardF) (C r s)
      (linear cardF cardF (C o o) (C (halfPoint B) o) B d H r s) := by
  intro C
  have e := interpolate B d H r s a b hB hd
  unfold interpolation at e
  have hi := (reciprocal B d H a b x y hB hd hn).andE₁
  ipra_name_ring with [hi,origin_name B d H r s hB hd,half_name B d H r s hB hd,
    kernel_name B d H o o a b hB hd,kernel_name B d H (halfPoint B) o a b hB hd,e]
    using [linearF,linear,cardF,second]

def expansion (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n) :=
  let W := value f g U V B d H a b x y
  let F := valueF f g
  crossEquivalent F (linearF F F) (W r s) (linear F F (W o o) (W (halfPoint B) o) B d H r s)

theorem expand (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] expansion f g U V B d H a b x y r s := by
  have p := cardinals B d H a b x y o o hB hd hn
  have q := cardinals B d H a b x y (halfPoint B) o hB hd hn
  unfold expansion
  ipra_name_ring with [hU,hV,p.andE₁,p.andE₂,q.andE₁,q.andE₂,
    origin_name B d H r s hB hd,half_name B d H r s hB hd,
    first_column B d H a b x y r s hB hd hn,second_column B d H a b x y r s hB hd hn]
    using [linearF,linear,valueF,value]

#print axioms first_column
#print axioms second_column
#print axioms expand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalSpan
