import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalCardinals

/-! Two arbitrary named values interpolate at any pair separated modulo sign and periods. The Plücker identity recovers each kernel section from these two samples. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalLagrange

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valueF (f g : PR 2) := addF (multiplyF f cardF) (multiplyF g cardF)

def value (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n) :=
  addData (multiplyData f cardF U (first B d H a b x y r s))
    (multiplyData g cardF V (second B d H a b x y r s))

theorem regular (f g : PR 2) (U V B d H : PTm n) (a b x y r s : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] pointCN (valueF f g) (value f g U V B d H a b x y r s) := by
  have h := cardinals B d H a b x y r s hB hd hn
  exact add_fast _ _ _ _ (multiply_fast _ _ _ _ hU h.andE₁) (multiply_fast _ _ _ _ hV h.andE₂)

theorem evaluate (f g : PR 2) (U V B d H : PTm n) (a b x y : ZT n)
    (hU : Γ ⊢[PRAAx] pointCN f U) (hV : Γ ⊢[PRAAx] pointCN g V)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] crossEquivalent (valueF f g) f (value f g U V B d H a b x y a b) U ⋏
      crossEquivalent (valueF f g) g (value f g U V B d H a b x y x y) V := by
  have h := nodes B d H a b x y hB hd hn
  refine .andI ?_ ?_
  · ipra_name_ring with [hU,hV,h.andE₁,h.andE₂.andE₁] using [valueF,value]
  · ipra_name_ring with [hU,hV,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂] using [valueF,value]

def reconstruction (B d H : PTm n) (a b x y r s t u : ZT n) :=
  let K := kernel B d H
  crossEquivalent kernelF (valueF kernelF kernelF)
    (K r s t u) (value kernelF kernelF (K a b t u) (K x y t u) B d H a b x y r s)

theorem reproduce (B d H : PTm n) (a b x y r s t u : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] reconstruction B d H a b x y r s t u := by
  have h := reciprocal B d H a b x y hB hd hn
  have hi := h.andE₁
  have eq := TerminalVacuumJacobiSigmaKernelFour.identity B d H r s t u x y a b hB hd
  have mid := NameTactics.multiply_cross eq hi
  unfold reconstruction
  refine cross_trans _ _ _ _ _ _ ?_ (cross_trans _ _ _ _ _ _ mid ?_)
  · ipra_name_ring with [kernel_name B d H r s t u hB hd,kernel_name B d H x y a b hB hd,
      hi,h.andE₂] using [cardF,first]
  · ipra_name_ring with [kernel_name B d H x y r s hB hd,kernel_name B d H r s a b hB hd,
      kernel_name B d H a b t u hB hd,kernel_name B d H x y t u hB hd,hi,skew B d H a b t u hB hd]
      using [valueF,value,cardF,first,second,minorF,minor]

#print axioms regular
#print axioms evaluate
#print axioms reproduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalLagrange
