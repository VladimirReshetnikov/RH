import IPRADerivations.Algebra.FiniteSeries.WordFieldSeparation
import IPRADerivations.Algebra.FiniteSeries.SeparatedPowers
import IPRADerivations.Algebra.FiniteFields.Words.OrderRoot

/-! # Separated roots in a packed monic coefficient algebra

Compute a field element of the prescribed order and transport each
proper positive power through the normalized coefficient code. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (size member subst_member order subst_order orderRoot subst_orderRoot)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fieldRoot (p d R H S m : PTm n) :=
  fieldCode p d R S (orderRoot p d H m)
omit [Coefficients] in
ipra_subst fieldRoot [subst_fieldCode,subst_orderRoot]

variable [MonicCoefficients] [PackedMonicCoefficients] [CoordinateCoefficients] {p d R H : PTm n}

theorem field_code_separated (S x m : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (mem : Γ ⊢[PRAAx] member p d x) (ord : Γ ⊢[PRAAx] order p d H x ≐ m) :
    Γ ⊢[PRAAx] separatedPowers p d R S (fieldCode p d R S x) m := by
  have eq := (WordField.cycle h mem).andE₂
  ipra_rw [ord] at eq using [WordField.subst_power]
  unfold separatedPowers
  refine .andI (field_code_period S x m h rel mem.andE₁ eq) ?_
  ipra_enter [small,ne] with [h,rel,mem,ord] using
    [WordField.subst_valid,subst_member,subst_order,subst_fieldCode]
  ipra_scope k sh Δ shifting [S,x]
  have hmem := WordField.power_mem h mem k
  exact field_separated S' _ _ h rel (field_code_power S' x' k h rel mem.andE₁) hmem
    (WordField.proper_power ord small ne)

theorem field_root (S m : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p d H) (rel : Γ ⊢[PRAAx] R ≐ H)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd m (size p d)) :
    Γ ⊢[PRAAx] separatedPowers p d R S (fieldRoot p d R H S m) m := by
  have x := WordField.order_root h hm hd
  exact field_code_separated S _ m h rel x.andE₁ x.andE₂

#print axioms field_code_separated
#print axioms field_root

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
