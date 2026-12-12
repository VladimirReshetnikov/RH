import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRounded

/-! Clear the common denominator of a rounded sample. The same
signed-real comparison works at scale W for a cycle and at scale
W² for a product of two table entries. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_congr)
open ComplexLogarithmRemainder (re im normSq normSq_eval eval_re_code eval_im_code)
open GaussianRationalSquareGrid (nearestX nearestY nativePoint point_represents
  subst_nearestX subst_nearestY subst_nativePoint)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalHorner (represents)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def realIndex (q W a : PTm n) := nearestX two W (sample q W a)
def imagIndex (q W a : PTm n) := nearestY two W (sample q W a)
def numer (q W a : PTm n) := nativePoint two W (realIndex q W a) (imagIndex q W a)

ipra_subst realIndex [subst_nearestX,subst_sample]
ipra_subst imagIndex [subst_nearestY,subst_sample]
ipra_subst numer [subst_nativePoint,subst_realIndex,subst_imagIndex]

theorem represents_rounded (q W a : PTm n) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] represents (rounded q W a) (numer q W a) W :=
  point_represents two W _ _ hw

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

theorem real_value (q W a : PTm n) :
    ZT.toZ Γ (re (numer q W a)) = 𝔞(realIndex q W a)-𝔞(two*W) := by
  rw [numer,nativePoint,eval_re_code,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]

theorem imag_value (q W a : PTm n) :
    ZT.toZ Γ (im (numer q W a)) = 𝔞(imagIndex q W a)-𝔞(two*W) := by
  rw [numer,nativePoint,eval_im_code,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_ofNat]

private theorem component (a : PTm n) :
    Γ ⊢[PRAAx] le (zabs (re a)*zabs (re a)) (normSq a) := by
  apply le_of_eq_add (d := zabs (im a)*zabs (im a))
  apply deriveNat
  rw [normSq_eval,Q.mk_add,map_add,zabs_sq,zabs_sq]
  ring

theorem upper (z a E B A L P M : PTm n) (he : Γ ⊢[PRAAx] le one E)
    (hb : Γ ⊢[PRAAx] le one B) (size : Γ ⊢[PRAAx] le (A*E) (B*L))
    (rep : Γ ⊢[PRAAx] represents z a E) (cap : Γ ⊢[PRAAx] bounded z A B)
    (value : ZT.toZ Γ (re a) = 𝔞(P)-𝔞(M)) :
    Γ ⊢[PRAAx] le P (M+L) := by
  have norm := bounded_to_cleared z a E A B he hb rep cap
  have real : Γ ⊢[PRAAx] le (B*zabs (re a)) (A*E) := by
    apply Common.le_of_sq_le
    exact le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (mul_le_mul_left (B*B) (component a)) norm)
  have h := Common.mul_cancel_le hb (le_trans real size)
  have eq : Γ ⊢[PRAAx] zabs (re a) ≐ zabs (⟨P,M⟩ : ZT n) := zabs_congr value
  have s : Γ ⊢[PRAAx] le (monus P M+monus M P) L := le_congr eq (.eqRefl _) h
  ipra_le sl (Common.le_add_monus P M) + sl s + 𝔞 (monus M P)

#print axioms upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
