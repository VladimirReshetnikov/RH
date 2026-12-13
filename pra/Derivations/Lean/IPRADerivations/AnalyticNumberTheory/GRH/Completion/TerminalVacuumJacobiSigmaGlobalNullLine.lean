import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalNullVector

/-! At singular pairs every null section is a multiple of a fixed cardinal section. The auxiliary node depends only on the residue class of the first address. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalNullLine

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (zeroF oneF zero_fast one_fast multiply_zero_right)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero)
open TerminalVacuumJacobiSigmaDyadicKernel (same)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelInterpolate (linearF linear linear_name)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroRatio (carries ratioF)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses)
open TerminalVacuumJacobiSigmaDyadicFibers (equal)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one excludes_zero)
open TerminalVacuumJacobiSigmaGlobalSolve (solution solve unique)
open TerminalVacuumJacobiSigmaGlobalLagrange (valueF value)
open TerminalVacuumJacobiSigmaGlobalCompatibility (compatible necessary sufficient)
open TerminalVacuumJacobiSigmaPeakSection (cover)
local notation "RF" => ratioF kernelF
local notation "firstRatio" => TerminalVacuumJacobiSigmaZeroAction.first
local notation "secondRatio" => TerminalVacuumJacobiSigmaZeroAction.second
local notation "o" => ZT.ofNat zero
open TerminalVacuumJacobiSigmaGlobalSingularData (fits supports auxiliary forced complete)
open TerminalVacuumJacobiSigmaGlobalFreeSample (fallback realize)
open TerminalVacuumJacobiSigmaKernel (diagonal skew)
open TerminalVacuumJacobiSigmaKernelAddition (interpolate)
open TerminalVacuumJacobiSigmaGlobalKernel (classify)
open TerminalVacuumJacobiSigmaGlobalCardinals (first second cardF cardinals)
open TerminalVacuumJacobiSigmaGlobalReproduction (recover)
open TerminalVacuumJacobiSigmaKernelInterpolate (at_origin at_half)
open TerminalVacuumJacobiSigmaGlobalNullVector (nullPair construct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstForm (f g : PR 2) (P Q B d H : PTm n) (a b r s : ZT n) :=
  crossEquivalent (linearF f g) (multiplyF f cardF) (linear f g P Q B d H r s)
    (multiplyData f cardF P (first B d H o o a b r s))

def secondForm (f g : PR 2) (P Q B d H : PTm n) (a b r s : ZT n) :=
  crossEquivalent (linearF f g) (multiplyF g cardF) (linear f g P Q B d H r s)
    (multiplyData g cardF Q (second B d H a b (halfPoint B) o r s))

theorem from_origin (f g : PR 2) (P Q B d H : PTm n) (a b r s : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN f P) (hQ : Γ ⊢[PRAAx] pointCN g Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF f g) zeroF (linear f g P Q B d H a b) zero)
    (hn : Γ ⊢[PRAAx] neg (same B o o a b)) :
    Γ ⊢[PRAAx] firstForm f g P Q B d H a b r s := by
  have c := cardinals B d H o o a b r s hB hd hn
  unfold firstForm
  refine cross_trans _ _ _ _ _ _ (recover f g P Q B d H o o a b r s hP hQ hB hd hn) ?_
  ipra_name_ring with [hP,ha,c.andE₁,c.andE₂,at_origin f g P Q B d H hP hQ hB hd] using [valueF,value]

theorem from_half (f g : PR 2) (P Q B d H : PTm n) (a b r s : ZT n)
    (hP : Γ ⊢[PRAAx] pointCN f P) (hQ : Γ ⊢[PRAAx] pointCN g Q)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] crossEquivalent (linearF f g) zeroF (linear f g P Q B d H a b) zero)
    (hn : Γ ⊢[PRAAx] neg (same B a b (halfPoint B) o)) :
    Γ ⊢[PRAAx] secondForm f g P Q B d H a b r s := by
  have c := cardinals B d H a b (halfPoint B) o r s hB hd hn
  unfold secondForm
  refine cross_trans _ _ _ _ _ _ (recover f g P Q B d H a b (halfPoint B) o r s hP hQ hB hd hn) ?_
  ipra_name_ring with [hQ,ha,c.andE₁,c.andE₂,at_half f g P Q B d H hP hQ hB hd] using [valueF,value]

def law (f g : PR 2) (P Q B d H : PTm n) (a b x y r s : ZT n) :=
  let K := kernel B d H
  (le one B ⋏ le (num 5) d) ⟶
    (same B a b x y ⟶ nullPair kernelF kernelF (K o o a b) (K (halfPoint B) o a b) B d H a b x y) ⋏
    (nullPair f g P Q B d H a b x y ⟶ same B a b x y ⋏
      ((neg (same B o o a b) ⋏ firstForm f g P Q B d H a b r s) ⋎
        (neg (same B a b (halfPoint B) o) ⋏ secondForm f g P Q B d H a b r s)))

theorem result (f g : PR 2) (P Q B d H : PTm n) (a b x y r s : ZT n) :
    Γ ⊢[PRAAx] law f g P Q B d H a b x y r s := by
  let Δ := nullPair f g P Q B d H a b x y :: (le one B ⋏ le (num 5) d) :: Γ
  have p : Δ ⊢[PRAAx] nullPair f g P Q B d H a b x y := Prf.hyp0
  have h : Δ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp1
  have c := TerminalVacuumJacobiSigmaGlobalNullVector.necessary f g P Q B d H a b x y h.andE₁ h.andE₂ p
  have e := p.andE₂
  refine .impI (.andI (.impI (construct _ _ _ _ _ _ _ Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0))
    (.impI (.andI c (.orE (auxiliary B d H a b h.andE₁ h.andE₂) ?_ ?_))))
  · exact .orI₁ (.andI Prf.hyp0 (from_origin f g P Q B d H a b r s e.andE₁.wk e.andE₂.andE₁.wk
      h.andE₁.wk h.andE₂.wk e.andE₂.andE₂.andE₁.wk Prf.hyp0))
  · exact .orI₂ (.andI Prf.hyp0 (from_half f g P Q B d H a b r s e.andE₁.wk e.andE₂.andE₁.wk
      h.andE₁.wk h.andE₂.wk e.andE₂.andE₂.andE₁.wk Prf.hyp0))

theorem nullity_closed (f g : PR 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 17
    (law f g (var 0) (var 1) (var 2) (var 3) (var 4)
      ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩ ⟨var 11,var 12⟩
      ⟨var 13,var 14⟩ ⟨var 15,var 16⟩) :=
  closeUniv 17 (result _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms from_origin
#print axioms from_half
#print axioms result
#print axioms nullity_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalNullLine
