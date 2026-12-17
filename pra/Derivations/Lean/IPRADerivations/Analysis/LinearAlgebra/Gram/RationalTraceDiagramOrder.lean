import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramStorage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramTables

/-! # A single trace order certificate for both filtered scans -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (rowValues)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalCoupled (imaginary subst_imaginary)
open RationalMatrixFamilies.PairScan (parameters subst_parameters)
open RationalMetricGraph (boundedOrder subst_boundedOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C f X q D i : PTm n}

def orderAt (E a C f X q D i : PTm n) :=
  let h := two*f
  isRatField E a h ⋏ boundedOrder E a C h X q D ⋏ imaginary E a C h i

ipra_subst orderAt [subst_isRatField,subst_boundedOrder,subst_imaginary]

def squareTrace (E C f : PTm n) :=
  pw (isqrt (traceMagnitude E C f)) two ≐ traceMagnitude E C f

ipra_subst squareTrace [subst_traceMagnitude]

def prepared (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :=
  (d.crossWeights c K).storedOrder.withScale

theorem stored_data (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k level N x : PTm n) (ord : Γ ⊢[PRAAx] orderAt E a C f X q D i)
    (sq : Γ ⊢[PRAAx] squareTrace E C f) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
    let p := (d.prepared c K).read w u
    let r := ((d.prepared c K).output mix c K).read w u
    Γ ⊢[PRAAx] (p.atRow mix r).orderData r.f X q D i ⋏ p.scales r.f ⋏ p.weights r := by
  intro u p r
  have dims : Γ ⊢[PRAAx] r.f ≐ f :=
    read_count (d.prepared c K) mix c K w M B H m z y v cfg k f level N (storeOrder E a C x)
  have fields := stored_fields (Γ := Γ) (d.crossWeights c K) w M B H m z y v cfg k f level N E a C x
  change Γ ⊢[PRAAx] (p.E ≐ E) ⋏ (p.a ≐ a) ⋏ (p.C ≐ C) at fields
  ipra_rcases fields as ⟨e,u₀,t⟩
  have data : Γ ⊢[PRAAx] orderAt p.E p.a p.C r.f X q D i ⋏ squareTrace p.E p.C r.f := by
    ipra_rw [e,u₀,t,dims] using [subst_orderAt,subst_squareTrace]
    exact .andI ord sq
  have bounds := read_scales (d.crossWeights c K).storedOrder mix c K w u data.andE₁.andE₂.andE₁ data.andE₂
  exact .andI data.andE₁ (.andI bounds (read_weights d.storedOrder.withScale mix c K w u))

def orders (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let p := d.read (var 0) (Syn.shift u)
    let r := (d.output mix c K).read (var 0) (Syn.shift u)
    (p.atRow mix r).orderData r.f (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i) ⋏
      p.scales r.f ⋏ p.weights r)

theorem stored_orders (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J M B H m z y v cfg k level N x : PTm n) (ord : Γ ⊢[PRAAx] orderAt E a C f X q D i)
    (sq : Γ ⊢[PRAAx] squareTrace E C f) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
    Γ ⊢[PRAAx] (d.prepared c K).orders mix c K J u X q D i := by
  dsimp only [orders]
  ipra_enter [hw] with [ord,sq] using [subst_orderAt,subst_squareTrace,rowValues,subst_storeOrder]
  exact stored_data d mix c K _ _ _ _ _ _ _ _ _ _ _ _ _ ord sq

#print axioms stored_data
#print axioms stored_orders

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
