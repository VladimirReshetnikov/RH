import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalDeterminant

/-! For arbitrary nodes A and X in distinct signed classes, K(X,Z)/K(X,A) and K(Z,A)/K(X,A) have the cardinal values (1,0) and (0,1) at A and X. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalCardinals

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (B d H : PTm n) (a b x y : ZT n) :=
  nameData (height B d H a b x y) (kernel B d H x y a b)

def cardF := multiplyF kernelF (nameF kernelF)

def first (B d H : PTm n) (a b x y r s : ZT n) :=
  multiplyData kernelF (nameF kernelF) (kernel B d H x y r s) (inverse B d H a b x y)

def second (B d H : PTm n) (a b x y r s : ZT n) :=
  multiplyData kernelF (nameF kernelF) (kernel B d H r s a b) (inverse B d H a b x y)

theorem reciprocal (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] pointCN (nameF kernelF) (inverse B d H a b x y) ⋏
      crossEquivalent cardF oneF (first B d H a b x y a b) (kernel B d H x y a b) := by
  have hf := kernel_name B d H x y a b hB hd
  have h := (classify B d H a b x y hB hd).andE₂.andE₂.andE₂.impE hn
  exact .andI (name_fast _ _ _ hf h) (product_one _ _ _ hf h)

theorem cardinals (B d H : PTm n) (a b x y r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] pointCN cardF (first B d H a b x y r s) ⋏
      pointCN cardF (second B d H a b x y r s) := by
  have hi := (reciprocal B d H a b x y hB hd hn).andE₁
  exact .andI (multiply_fast _ _ _ _ (kernel_name B d H x y r s hB hd) hi)
    (multiply_fast _ _ _ _ (kernel_name B d H r s a b hB hd) hi)

theorem nodes (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hn : Γ ⊢[PRAAx] neg (same B a b x y)) :
    Γ ⊢[PRAAx] crossEquivalent cardF oneF (first B d H a b x y a b) (kernel B d H x y a b) ⋏
      crossEquivalent cardF zeroF (second B d H a b x y a b) zero ⋏
      crossEquivalent cardF zeroF (first B d H a b x y x y) zero ⋏
      crossEquivalent cardF oneF (second B d H a b x y x y) (kernel B d H x y a b) := by
  have h := reciprocal B d H a b x y hB hd hn
  refine .andI h.andE₂ (.andI ?_ (.andI ?_ h.andE₂))
  · ipra_name_ring with [diagonal B d H zero a b hB hd,h.andE₁] using [cardF,second]
  · ipra_name_ring with [diagonal B d H zero x y hB hd,h.andE₁] using [cardF,first]

#print axioms reciprocal
#print axioms cardinals
#print axioms nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalCardinals
