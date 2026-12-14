import IPRADerivations.Algebra.DividedPowers.TableLinear
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.ActionInverse

/-! # Reducing raw divided-power tables before arithmetic

Multiplying every entry by the coefficient unit and retaining the
first N entries defines an idempotent operation. This lets us
identify tables at the desired precision even for noncanonical codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

structure TableContext (Γ : List (Fm PTm n)) where
  q : PTm n
  F : PTm n
  R : PTm n
  S : PTm n
  N : PTm n
  hq : Γ ⊢[PRAAx] le two q
  hF : Γ ⊢[PRAAx] le one F
  hR : Γ ⊢[PRAAx] lt R (pw q F)

variable (c : TableContext Γ)

omit [Coefficients] in
theorem table_modulus_pos : Γ ⊢[PRAAx] le one c.q := le_trans Common.one_le_two c.hq

def reduceTable (c : TableContext Γ) (X : PTm n) :=
  jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) X

theorem reduce_table_congr {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] reduceTable c X ≐ reduceTable c Y :=
  jet_act_congr _ _ _ _ _ (.eqRefl _) h

theorem reduce_table_twice (X : PTm n) :
    Γ ⊢[PRAAx] reduceTable c (reduceTable c X) ≐ reduceTable c X :=
  (jet_act_pair _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
    (jet_act_congr _ _ _ _ _ (unit_square _ _ _ _ c.hq c.hF c.hR) (.eqRefl _))

theorem reduce_table_add (X Y : PTm n) :
    Γ ⊢[PRAAx] reduceTable c (jetAdd c.q c.F c.N X Y) ≐
      jetAdd c.q c.F c.N (reduceTable c X) (reduceTable c Y) :=
  jet_act_add _ _ _ _ _ _ _ _ (table_modulus_pos c)

theorem reduce_table_scale (a X : PTm n) :
    Γ ⊢[PRAAx] reduceTable c (jetScale c.q c.F c.N a X) ≐ jetScale c.q c.F c.N a (reduceTable c X) :=
  jet_act_scale _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF

theorem reduce_table_mul (X Y : PTm n) :
    let mul := tableMul c.q c.F c.R c.S c.N
    Γ ⊢[PRAAx] reduceTable c (mul X Y) ≐ mul (reduceTable c X) (reduceTable c Y) := by
  have comm := table_mul_comm (Γ := Γ) c.q c.F c.R c.S c.N
  refine (reduce_table_twice c _).eqSymm.eqTrans ?_
  refine (reduce_table_congr c ?_).eqTrans (table_act_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm
  refine (reduce_table_congr c (comm _ _ (table_modulus_pos c) c.hF)).eqTrans ?_
  refine Prf.eqTrans ?_ (comm _ _ (table_modulus_pos c) c.hF)
  exact (table_act_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm

#print axioms table_modulus_pos
#print axioms reduce_table_congr
#print axioms reduce_table_twice
#print axioms reduce_table_add
#print axioms reduce_table_scale
#print axioms reduce_table_mul

end LeanProofs.IPRA.Algebra.DividedPowers
