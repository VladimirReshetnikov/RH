import IPRADerivations.Algebra.QuadraticPrincipalImage
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.QuadraticFractionProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelProjection

/-! # Finite matrix evaluation at the selected level

For any positive clearing denominator H, evaluate the Fourier test on
the residues of a rectangular matrix and its argument modulo H M².
The target on the original coordinates includes the integrality test.
A successful test gives the principal quotient after applying any
integral quadratic-linear functional. The construction of these
matrices from the two moved spaces is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Algebra
open QuadraticPrincipalIdeal (scale imageLaw image_quotient norm_square)
open LeanProofs.IPRA.ZB (action actionArgs)
open LeanProofs.IPRA.Analysis.FiniteFourier (digitFrame digit_frame)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelSplitRoot (formConstant)
open PrincipalLevelOrder (piM order_data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def levelFrame (R S f r v : ZB) (H N L p y j P w : PTm 1) (z : QT 1) :=
  let d := s.twist
  let Q := progressionModulus s.leftModulus d x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  let u := -ZT.ofNat (formConstant d)
  let o := ZT.ofNat one
  let π := piM d Q b W
  let M := principalProduct d Q b W
  digitFrame R S f u o π M H N L p y j ⋏
    imageLaw (action R f) (action S f) r v u o (QT.mul u o π π) (scale (ZT.ofNat P) z)
      (M*M) H N (actionArgs L p y) w

theorem level_frame (R S f r v : ZB) (H N L p y j P w : PTm 1) (z : QT 1)
    (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] levelFrame s x t R S f r v H N L p y j P w z := by
  have a := level_inputs s x t left src large div
  have pair := order_data _ _ _ _ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂
  dsimp only at pair
  ipra_rcases pair as ⟨hp,hq,hlt,hm,_,hc,disc,hn⟩
  refine .andI ?_ (image_quotient _ _ r v _ _ _ _ _ H N _ w
    (Common.one_le_mul _ _ hm hm) hh (norm_square _ _ _ _ hn))
  exact digit_frame R S f _ _ _ _ H N L p y j _ _ _ _ hm hh hn
    (QuadraticCoprime.bezout _ _ _ _ _ hp hq hlt hn) (QuadraticCoprime.inverse_negative _ _ _ disc hc)

theorem level_frame_closed (R S f r v : ZB) (H N L p y j P w : PTm 1) (z : QT 1)
    (left : s.leftModulus = num 18480) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      ((source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ⋏
        le (cutoffWithSupply supplyThreshold s t) x ⋏ dvd s.leftModulus (two*(s.twist+one)) ⋏
        le one H ⟶ levelFrame s x t R S f r v H N L p y j P w z) :=
  closeUniv 1 (.impI (level_frame s x t R S f r v H N L p y j P w z left
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

#print axioms level_frame
#print axioms level_frame_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
