import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import Mathlib.Algebra.Ring.Equiv

/-! # Mutually inverse coefficient homomorphisms give an isomorphism of table rings

Two coefficient packets can present the same ring, for example two monic
presentations of one algebra. A pair of coefficient homomorphisms `f`, `g`
between them that are inverse to each other on reduced vectors,

  `g (f v) = 1·v` and `f (g v) = 1·v`,

induces mutually inverse ring homomorphisms of the rings of divided-power
tables of the two packets at equal lengths:

* `coeffLeftInverse f g q F x y`: the law `g (f v) = 1·v` for every vector;
* `of_table_reduced_entries`: a table whose entries are the reductions `1·Y_i`
  of the entries of `Y` has the class of `Y`;
* `coefficientMap_left_inverse`: `coefficientMap g ∘ coefficientMap f` is the
  identity of `Carrier c`;
* `tableRingEquiv`: the ring isomorphism `Carrier c ≃+* Carrier b`.

So every statement of the table ring over one presentation is equivalent to
the transported statement over the other. The hypotheses are those in the
conclusion of `FiniteSeries.monic_presentation_iso`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `g` after `f` is the reduction `v ↦ 1·v` of the packet `(q, F)`. -/
def coeffLeftInverse (f g : PTm 2) (q F x y : PTm n) :=
  Fm.all (inst2 g (inst2 f (var 0) (Syn.shift x)) (Syn.shift y) ≐
    coeffScale (Syn.shift q) (Syn.shift F) one (var 0))
omit [Coefficients] in
ipra_subst coeffLeftInverse [subst_inst2,subst_coeffScale,Syn.subst_shift,Syn.shift_subst]

theorem coeff_left_inverse_at {f g : PTm 2} {q F x y : PTm n}
    (h : Γ ⊢[PRAAx] coeffLeftInverse f g q F x y) (v : PTm n) :
    Γ ⊢[PRAAx] inst2 g (inst2 f v x) y ≐ coeffScale q F one v := by
  ipra_elim h at v using [coeffLeftInverse,subst_inst2,subst_coeffScale]

private theorem unit_reduced (q F R S v w : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) (h : Γ ⊢[PRAAx] w ≐ coeffScale q F one v) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) w ≐ coeffMul q F R S (coeffUnit q F R S) v :=
  (mul_pair_congr _ _ _ _ (.eqRefl _) h).eqTrans
    ((coeff_scalar_right q F R S one _ v hq hF).eqTrans (one_product q F R S _ v hq))

/-- A table whose entries are the reductions of the entries of `Y` has the class of `Y`. -/
theorem of_table_reduced_entries (c : TableContext Γ) (X Y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c.N) ⟶
      entry (Syn.shift X) (var 0) ≐
        coeffScale (Syn.shift c.q) (Syn.shift c.F) one (entry (Syn.shift Y) (var 0)))) :
    ofTable c X = ofTable c Y := by
  have hq := table_modulus_pos c
  have hF := c.hF
  apply (of_table_eq c).2
  unfold reduceTable
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_jetAct,subst_coeffUnit]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  exact unit_reduced _ _ _ _ _ _ hq hF (h.allOpen.wk.impE hi)

variable [ModularCoefficients]

/-- If `g ∘ f` is the reduction of the first packet, the induced map of table rings of `g` is a
left inverse of that of `f`. -/
theorem coefficientMap_left_inverse (c b : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S c.q c.F c.R c.S y)
    (len₁ : Γ ⊢[PRAAx] le b.N c.N) (len₂ : Γ ⊢[PRAAx] le c.N b.N)
    (inv : Γ ⊢[PRAAx] coeffLeftInverse f g c.q c.F x y) (e : Carrier c) :
    coefficientMap b c g y homg len₂ (coefficientMap c b f x homf len₁ e) = e := by
  induction e using table_ind c with
  | _ A =>
    refine of_table_reduced_entries c _ _ ?_
    ipra_enter [hi] with [len₂,inv] using [subst_jetMap,subst_coeffLeftInverse]
    refine (jet_map_at g _ _ _ _ (lt_of_lt_of_le hi len₂)).eqTrans ?_
    refine (congrInst2 g (jet_map_at f _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
    exact coeff_left_inverse_at inv _

/-- Mutually inverse coefficient homomorphisms induce an isomorphism of the table rings. -/
def tableRingEquiv (c b : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S c.q c.F c.R c.S y)
    (len₁ : Γ ⊢[PRAAx] le b.N c.N) (len₂ : Γ ⊢[PRAAx] le c.N b.N)
    (invL : Γ ⊢[PRAAx] coeffLeftInverse f g c.q c.F x y)
    (invR : Γ ⊢[PRAAx] coeffLeftInverse g f b.q b.F y x) : Carrier c ≃+* Carrier b :=
  RingEquiv.ofRingHom (coefficientMap c b f x homf len₁) (coefficientMap b c g y homg len₂)
    (RingHom.ext fun e => coefficientMap_left_inverse b c g f y x homg homf len₂ len₁ invR e)
    (RingHom.ext fun e => coefficientMap_left_inverse c b f g x y homf homg len₁ len₂ invL e)

theorem tableRingEquiv_apply (c b : TableContext Γ) (f g : PTm 2) (x y : PTm n)
    (homf : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (homg : Γ ⊢[PRAAx] coeffHom g b.q b.F b.R b.S c.q c.F c.R c.S y)
    (len₁ : Γ ⊢[PRAAx] le b.N c.N) (len₂ : Γ ⊢[PRAAx] le c.N b.N)
    (invL : Γ ⊢[PRAAx] coeffLeftInverse f g c.q c.F x y)
    (invR : Γ ⊢[PRAAx] coeffLeftInverse g f b.q b.F y x) (e : Carrier c) :
    tableRingEquiv c b f g x y homf homg len₁ len₂ invL invR e =
      coefficientMap c b f x homf len₁ e := rfl

#print axioms coeff_left_inverse_at
#print axioms of_table_reduced_entries
#print axioms coefficientMap_left_inverse
#print axioms tableRingEquiv
#print axioms tableRingEquiv_apply

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
