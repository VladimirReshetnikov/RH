import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSchedulePrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeAddressCover

/-! # A prime kernel list with two computed cutoffs

The first prefix contains precisely the degree-one entries up to
the smaller bound. The second contains precisely the entries of
degree at most the sieve cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_iff_iff of_derivation)

def orderedRows (b : ClassTable) (B : PTm 1) := b.rawRows.scheduled b.rawFlag b.rawCount B

def orderedCount (b : ClassTable) (B k : PTm 1) := b.rawRows.prefixSize b.rawFlag b.rawCount B k

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}

theorem rawCount_pos (b : ClassTable) : le one b.rawCount ∈ theory M x := by
  ipra_derive []
  exact Common.one_le_succ _

theorem orderedCount_mono (b : ClassTable) (B : PTm 1) {i j : PTm 1} (h : le i j ∈ theory M x) :
    le (b.orderedCount B i) (b.orderedCount B j) ∈ theory M x :=
  b.rawRows.prefixSize_mono b.rawFlag b.rawCount B h

theorem ordered_list (ord : orderData b.E b.e b.d b.D ∈ theory M x) (B : PTm 1) :
    (b.orderedRows B).PrimeList M x (b.orderedCount B (succ two)) :=
  ((raw_candidates ord).blocks (rawCount_pos b) (b.rawRows.slots B) (b.rawCount * succ two)).primeList

theorem ordered_fit_iff (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (ht : lt t (b.orderedCount B (succ two)) ∈ theory M x) :
    lt t (b.orderedCount B two) ∈ theory M x ↔ le ((b.orderedRows B).degree t) b.v ∈ theory M x :=
  ((raw_candidates ord).scheduled_prefix (rawCount_pos b) ht two).trans
    (mem_iff_iff.mp (of_derivation .nil (kernelSlot_fit _ _ _ _)))

theorem ordered_first_iff (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (ht : lt t (b.orderedCount B (succ two)) ∈ theory M x) :
    lt t (b.orderedCount B one) ∈ theory M x ↔ le ((b.orderedRows B).degree t) b.v ∈ theory M x ∧
      ((b.orderedRows B).degree t ≐ (b.orderedRows B).modulus t) ∈ theory M x ∧ le ((b.orderedRows B).degree t) B ∈ theory M x :=
  ((raw_candidates ord).scheduled_prefix (rawCount_pos b) ht one).trans
    (mem_iff_iff.mp (of_derivation .nil (kernelSlot_first _ _ _ _)))

#print axioms rawCount_pos
#print axioms orderedCount_mono
#print axioms ordered_list
#print axioms ordered_fit_iff
#print axioms ordered_first_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
