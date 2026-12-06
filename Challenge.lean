module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

namespace Mathoverflow485521
open CategoryTheory
open Finset (univ Icc Ico Iio sum_empty sum_insert sum_singleton sum_add_distrib card_empty)
open Finset (card_singleton card_range card_univ card_image_of_injective card_image_le)
open Finset (notMem_empty mem_erase card_erase_of_mem eq_empty_iff_forall_notMem)
open Finset (eq_singleton_iff_unique_mem filter_true_of_mem filter_false_of_mem prod_insert)
open Finset (prod_empty sup'_le le_sup' inf'_le le_inf')
open Fintype (card)
abbrev SimplexGrid (p : ℕ × ℕ) : Type :=
  Fin (p.1 + 1) × Fin (p.2 + 1)
structure SimplexCat : Type where
  len : ℕ
instance : CategoryTheory.SmallCategory SimplexCat where
  Hom A B := Fin (A.len + 1) →o Fin (B.len + 1)
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
structure Delta2 : Type where
  dims : ℕ × ℕ
instance : CategoryTheory.SmallCategory Delta2 where
  Hom A B := SimplexGrid A.dims →o SimplexGrid B.dims
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
def Delta2PrimeCarrier : ℕ ⊕ (ℕ × ℕ) → Type
  | Sum.inl n => Fin (n + 1)
  | Sum.inr p => Fin (p.1 + 1) × Fin (p.2 + 1)
instance (s : ℕ ⊕ (ℕ × ℕ)) : PartialOrder (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => (inferInstance : PartialOrder (Fin (n + 1)))
  | Sum.inr p => (inferInstance : PartialOrder (Fin (p.1 + 1) × Fin (p.2 + 1)))
instance (s : ℕ ⊕ (ℕ × ℕ)) : Fintype (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => (inferInstance : Fintype (Fin (n + 1)))
  | Sum.inr p => (inferInstance : Fintype (Fin (p.1 + 1) × Fin (p.2 + 1)))
instance (s : ℕ ⊕ (ℕ × ℕ)) : Nonempty (Delta2PrimeCarrier s) :=
  match s with
  | Sum.inl n => ⟨(0 : Fin (n + 1))⟩
  | Sum.inr p => ⟨((0 : Fin (p.1 + 1)), (0 : Fin (p.2 + 1)))⟩
structure Delta2Prime : Type where
  shape : ℕ ⊕ (ℕ × ℕ)
instance : CategoryTheory.SmallCategory Delta2Prime where
  Hom A B := Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape
  id _ := OrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
structure FinPosCat : Type where
  rank : ℕ
  ord : PartialOrder (Fin (rank + 1))
instance : CategoryTheory.SmallCategory FinPosCat where
  Hom A B := @OrderHom (Fin (A.rank + 1)) (Fin (B.rank + 1)) A.ord.toPreorder B.ord.toPreorder
  id A := @OrderHom.id (Fin (A.rank + 1)) A.ord.toPreorder
  comp {A B C} f g :=
    @OrderHom.comp (Fin (A.rank + 1)) (Fin (B.rank + 1)) (Fin (C.rank + 1))
      A.ord.toPreorder B.ord.toPreorder C.ord.toPreorder g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
def inclDelta2 : CategoryTheory.Functor Delta2 Delta2Prime where
  obj A := ⟨Sum.inr A.dims⟩
  map {A B} f := (f : SimplexGrid A.dims →o SimplexGrid B.dims)
  map_id _ := rfl
  map_comp _ _ := rfl
def shapeToDims : ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ
  | Sum.inl n => (n, 0)
  | Sum.inr p => p
def shapeToGrid : ∀ s : ℕ ⊕ (ℕ × ℕ), Delta2PrimeCarrier s ≃o SimplexGrid (shapeToDims s)
  | Sum.inl n =>
      { toFun := fun i : Fin (n + 1) => (i, (0 : Fin 1))
        invFun := fun x : Fin (n + 1) × Fin 1 => x.1
        left_inv := fun _ => rfl
        right_inv := fun x => Prod.ext rfl (Fin.eq_zero x.2).symm
        map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩ }
  | Sum.inr p => OrderIso.refl (SimplexGrid p)
def retractDelta2Prime : CategoryTheory.Functor Delta2Prime Delta2 where
  obj A := ⟨shapeToDims A.shape⟩
  map {A B} f :=
    (shapeToGrid B.shape).toOrderEmbedding.toOrderHom.comp
      ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f).comp
        (shapeToGrid A.shape).symm.toOrderEmbedding.toOrderHom)
  map_id A := OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).apply_symm_apply x)
  map_comp {A B C} f g := OrderHom.ext _ _ (funext fun x =>
    congrArg (fun y => shapeToGrid C.shape
      ((show Delta2PrimeCarrier B.shape →o Delta2PrimeCarrier C.shape from g) y))
      ((shapeToGrid B.shape).symm_apply_apply
        ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f)
          ((shapeToGrid A.shape).symm x))).symm)
def delta2EquivDelta2Prime : CategoryTheory.Equivalence Delta2 Delta2Prime where
  functor := inclDelta2
  inverse := retractDelta2Prime
  unitIso := CategoryTheory.NatIso.ofComponents (fun A => CategoryTheory.Iso.refl A)
    (fun _ => rfl)
  counitIso :=
    { hom :=
        { app := fun A =>
            ((shapeToGrid A.shape).symm.toOrderEmbedding.toOrderHom :
              inclDelta2.obj (retractDelta2Prime.obj A) ⟶ A)
          naturality := fun A B f => OrderHom.ext _ _ (funext fun x =>
            (shapeToGrid B.shape).symm_apply_apply
              ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f)
                ((shapeToGrid A.shape).symm x))) }
      inv :=
        { app := fun A =>
            ((shapeToGrid A.shape).toOrderEmbedding.toOrderHom :
              A ⟶ inclDelta2.obj (retractDelta2Prime.obj A))
          naturality := fun A B f => OrderHom.ext _ _ (funext fun x =>
            congrArg (fun y => shapeToGrid B.shape
              ((show Delta2PrimeCarrier A.shape →o Delta2PrimeCarrier B.shape from f) y))
              ((shapeToGrid A.shape).symm_apply_apply x).symm) }
      hom_inv_id := CategoryTheory.NatTrans.ext (funext fun A =>
        OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).apply_symm_apply x))
      inv_hom_id := CategoryTheory.NatTrans.ext (funext fun A =>
        OrderHom.ext _ _ (funext fun x => (shapeToGrid A.shape).symm_apply_apply x)) }
  functor_unitIso_comp _ := rfl
def simplexToDelta2Prime : CategoryTheory.Functor SimplexCat Delta2Prime where
  obj A := ⟨Sum.inl A.len⟩
  map {A B} f := (show Fin (A.len + 1) →o Fin (B.len + 1) from f)
  map_id _ := rfl
  map_comp _ _ := rfl
def simplexToDelta2 : CategoryTheory.Functor SimplexCat Delta2 where
  obj A := ⟨(A.len, 0)⟩
  map {A B} f :=
    ⟨fun x : Fin (A.len + 1) × Fin 1 =>
      ((show Fin (A.len + 1) →o Fin (B.len + 1) from f) x.1, (0 : Fin 1)),
      fun _ _ h => ⟨(show Fin (A.len + 1) →o Fin (B.len + 1) from f).monotone h.1, le_rfl⟩⟩
  map_id _ := OrderHom.ext _ _ (funext fun x => Prod.ext rfl (Fin.eq_zero x.2).symm)
  map_comp _ _ := rfl
def prodSimplexToDelta2 : CategoryTheory.Functor (SimplexCat × SimplexCat) Delta2 where
  obj P := ⟨(P.1.len, P.2.len)⟩
  map {P Q} fg :=
    OrderHom.prodMap (show Fin (P.1.len + 1) →o Fin (Q.1.len + 1) from fg.1)
      (show Fin (P.2.len + 1) →o Fin (Q.2.len + 1) from fg.2)
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev CatCenter (C : Type*) [CategoryTheory.Category C] :=
  CategoryTheory.NatTrans (CategoryTheory.Functor.id C) (CategoryTheory.Functor.id C)
abbrev CatEndo (C : Type*) [CategoryTheory.Category C] :=
  Σ A : C, Quiver.Hom A A
inductive TraceRel (C : Type*) [CategoryTheory.Category C] : CatEndo C → CatEndo C → Prop
  | swap {A B : C} (f : Quiver.Hom A B) (g : Quiver.Hom B A) :
      TraceRel C ⟨A, CategoryTheory.CategoryStruct.comp f g⟩
        ⟨B, CategoryTheory.CategoryStruct.comp g f⟩
def CatTrace (C : Type*) [CategoryTheory.Category C] :=
  Quot (TraceRel C)
def traceMap (C : Type*) [CategoryTheory.Category C] : CatEndo C → CatTrace C :=
  Quot.mk (TraceRel C)
def traceFunctor {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (F : CategoryTheory.Functor C D) : CatTrace C → CatTrace D :=
  Quot.lift (fun e => traceMap D ⟨F.obj e.1, F.map e.2⟩) (fun _ _ h =>
    match h with
    | TraceRel.swap f g =>
        Eq.trans
          (congrArg (fun k => traceMap D ⟨F.obj _, k⟩) (F.map_comp f g))
          (Eq.trans
            (Quot.sound (TraceRel.swap (F.map f) (F.map g)))
            (congrArg (fun k => traceMap D ⟨F.obj _, k⟩) (Eq.symm (F.map_comp g f)))))
structure TraceCowedge (C : Type*) [CategoryTheory.Category C] (X : Type*) where
  app : ∀ A : C, Quiver.Hom A A → X
  dinatural : ∀ {A B : C} (f : Quiver.Hom A B) (g : Quiver.Hom B A),
    app A (CategoryTheory.CategoryStruct.comp f g) =
      app B (CategoryTheory.CategoryStruct.comp g f)
def catTraceCowedgeEquiv (C : Type*) [CategoryTheory.Category C] (X : Type*) :
    (CatTrace C → X) ≃ TraceCowedge C X where
  toFun h :=
    { app := fun A f => h (traceMap C ⟨A, f⟩)
      dinatural := fun f g => congrArg h (Quot.sound (TraceRel.swap f g)) }
  invFun w :=
    Quot.lift (fun e => w.app e.1 e.2)
      (fun _ _ r => match r with | TraceRel.swap f g => w.dinatural f g)
  left_inv _ := funext (Quot.ind fun _ => rfl)
  right_inv _ := rfl
theorem catTrace_cowedge_equiv (C : Type*) [CategoryTheory.Category C] :
    (∀ (X : Type*) (h : CatTrace C → X) (A : C) (f : A ⟶ A),
      (catTraceCowedgeEquiv C X h).app A f = h (traceMap C ⟨A, f⟩)) ∧
    traceFunctor (CategoryTheory.Functor.id C) = id ∧
    (∀ (D E : Type*) [CategoryTheory.Category D] [CategoryTheory.Category E]
      (F : CategoryTheory.Functor C D) (G : CategoryTheory.Functor D E),
      traceFunctor (F.comp G) = traceFunctor G ∘ traceFunctor F) ∧
    (∀ (D : Type*) [CategoryTheory.Category D]
      (F G : CategoryTheory.Functor C D), Nonempty (F ≅ G) →
      traceFunctor F = traceFunctor G) := by
  sorry
def karoubiTraceForget (C : Type*) [CategoryTheory.Category C] :
    CatTrace (CategoryTheory.Idempotents.Karoubi C) → CatTrace C :=
  Quot.lift (fun e => traceMap C ⟨e.1.X, e.2.f⟩)
    (fun _ _ h => match h with | TraceRel.swap f g => Quot.sound (TraceRel.swap f.f g.f))
theorem catTrace_equivalence_and_karoubi (C : Type*) [CategoryTheory.Category C] :
    (∀ (D : Type*) [CategoryTheory.Category D] (E : CategoryTheory.Equivalence C D),
      Function.LeftInverse (traceFunctor E.inverse) (traceFunctor E.functor) ∧
      Function.RightInverse (traceFunctor E.inverse) (traceFunctor E.functor)) ∧
    Function.LeftInverse (karoubiTraceForget C)
      (traceFunctor (CategoryTheory.Idempotents.toKaroubi C)) ∧
    Function.RightInverse (karoubiTraceForget C)
      (traceFunctor (CategoryTheory.Idempotents.toKaroubi C)) := by
  sorry
theorem centers_trivial_and_delta2_equiv :
    (∀ η : CatCenter SimplexCat, η = CategoryTheory.NatTrans.id _) ∧
    (∀ η : CatCenter Delta2, η = CategoryTheory.NatTrans.id _) ∧
    (∀ η : CatCenter Delta2Prime, η = CategoryTheory.NatTrans.id _) ∧
    Function.Bijective (traceFunctor inclDelta2) ∧
    (∀ A B : SimplexCat,
      Function.Bijective (fun f : A ⟶ B => simplexToDelta2Prime.map f)) ∧
    (∀ P Q : SimplexCat × SimplexCat,
      Function.Injective (fun f : P ⟶ Q => prodSimplexToDelta2.map f)) ∧
    ¬ (∀ P Q : SimplexCat × SimplexCat,
      Function.Surjective (fun f : P ⟶ Q => prodSimplexToDelta2.map f)) := by
  sorry
abbrev EventualCore {P : Type*} [PartialOrder P] (f : P →o P) :=
  { x : P // ∀ k : ℕ, ∃ y : P, (f^[k]) y = x }
def eventualCoreMap {P : Type*} [PartialOrder P] (f : P →o P) :
    EventualCore f →o EventualCore f where
  toFun x :=
    ⟨f x.1, fun k =>
      match k with
      | 0 => ⟨f x.1, rfl⟩
      | m + 1 =>
          match x.2 m with
          | ⟨y, hy⟩ => ⟨y, Eq.trans (Function.iterate_succ_apply' f m y) (congrArg f hy)⟩⟩
  monotone' _ _ h := f.monotone h
def CoreAutEquiv {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P →o P) (g : Q →o Q) : Prop :=
  ∃ φ : EventualCore f ≃o EventualCore g,
    ∀ x : EventualCore f, φ (eventualCoreMap f x) = eventualCoreMap g (φ x)
def iterOrderHom {P : Type*} [PartialOrder P] (f : P →o P) : ℕ → (P →o P)
  | 0 => OrderHom.id
  | k + 1 => f.comp (iterOrderHom f k)
theorem eventualCore_idempotent_and_trace_invariant
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] (f : P →o P) :
    Nonempty (EventualCore f) ∧
    (∀ x : P, (∀ k : ℕ, ∃ y : P, (f^[k]) y = x) ↔ x ∈ Set.range (f^[Fintype.card P])) ∧
    (∃ σ : EventualCore f ≃o EventualCore f, ∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧
    (∃ e : P →o P,
      (∃ r : ℕ, 1 ≤ r ∧ iterOrderHom f r = e) ∧
      e.comp e = e ∧
      (∀ x : P, e x = x ↔ (∀ k : ℕ, ∃ y : P, (f^[k]) y = x)) ∧
      (∀ d : P →o P, (∃ s : ℕ, 1 ≤ s ∧ iterOrderHom f s = d) → d.comp d = d → d = e)) ∧
    (∀ (Q : Type*) [PartialOrder Q] [Finite Q] (u : P →o Q) (v : Q →o P),
      CoreAutEquiv (v.comp u) (u.comp v)) := by
  sorry
structure FinPosAut : Type where
  rank : ℕ
  ord : PartialOrder (Fin (rank + 1))
  aut : @OrderIso (Fin (rank + 1)) (Fin (rank + 1)) ord.toLE ord.toLE
def FinPosAutRel (X Y : FinPosAut) : Prop :=
  ∃ φ : @OrderIso (Fin (X.rank + 1)) (Fin (Y.rank + 1)) X.ord.toLE Y.ord.toLE,
    ∀ a : Fin (X.rank + 1), φ (X.aut a) = Y.aut (φ a)
def FinPosAutClass : Type :=
  Quot FinPosAutRel
theorem finPosCat_trace_equiv :
    (∀ X Y : FinPosAut,
      Quot.mk FinPosAutRel X = Quot.mk FinPosAutRel Y ↔ FinPosAutRel X Y) ∧
    (∃ Φ : CatTrace FinPosCat ≃ FinPosAutClass,
      (∀ X : FinPosAut,
        Φ (traceMap FinPosCat ⟨⟨X.rank, X.ord⟩,
          @OrderHom.mk _ _ X.ord.toPreorder X.ord.toPreorder X.aut
            (fun _ _ h => X.aut.map_rel_iff.mpr h)⟩) =
          Quot.mk FinPosAutRel X) ∧
      (∀ e₁ e₂ : CatEndo FinPosCat,
        traceMap FinPosCat e₁ = traceMap FinPosCat e₂ ↔
          @CoreAutEquiv (Fin (e₁.1.rank + 1)) (Fin (e₂.1.rank + 1))
            e₁.1.ord e₂.1.ord e₁.2 e₂.2)) := by
  sorry
def simplexFixCard {n : ℕ} (f : Fin (n + 1) →o Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 1) => f x = x)).card
theorem simplexCat_trace_equiv_pnat :
    (∀ (n : ℕ) (f : Fin (n + 1) →o Fin (n + 1)),
      1 ≤ simplexFixCard f ∧
      (∀ x : Fin (n + 1), (∀ k : ℕ, ∃ y, (f^[k]) y = x) ↔ f x = x) ∧
      eventualCoreMap f = OrderHom.id) ∧
    (∃ Φ : CatTrace SimplexCat ≃ ℕ+,
      ∀ e : CatEndo SimplexCat, (Φ (traceMap SimplexCat e) : ℕ) = simplexFixCard e.2) ∧
    (∀ e₁ e₂ : CatEndo SimplexCat,
      traceMap SimplexCat e₁ = traceMap SimplexCat e₂ ↔
        simplexFixCard e₁.2 = simplexFixCard e₂.2) ∧
    (∃ f g h : Fin 3 →o Fin 3,
      (∃ u v : Fin 3 →o Fin 3, f = u.comp v ∧ g = v.comp u) ∧
      (∃ u v : Fin 3 →o Fin 3, g = u.comp v ∧ h = v.comp u) ∧
      ¬ (∃ u v : Fin 3 →o Fin 3, f = u.comp v ∧ h = v.comp u)) := by
  sorry
def IsOrderDimLeTwo (K : Type*) [PartialOrder K] : Prop :=
  ∃ L₁ L₂ : LinearOrder K,
    ∀ x y : K, x ≤ y ↔ (@LE.le K L₁.toLE x y ∧ @LE.le K L₂.toLE x y)
abbrev latticeOfRetract {K P : Type*} [PartialOrder K] [Lattice P]
    (ι : K →o P) (r : P →o K) (hri : ∀ k : K, r (ι k) = k) : Lattice K where
  sup a b := r (ι a ⊔ ι b)
  le_sup_left a _ := Eq.trans_le (hri a).symm (r.monotone le_sup_left)
  le_sup_right _ b := Eq.trans_le (hri b).symm (r.monotone le_sup_right)
  sup_le _ _ c hac hbc :=
    (r.monotone (sup_le (ι.monotone hac) (ι.monotone hbc))).trans_eq (hri c)
  inf a b := r (ι a ⊓ ι b)
  inf_le_left a _ := (r.monotone inf_le_left).trans_eq (hri a)
  inf_le_right _ b := (r.monotone inf_le_right).trans_eq (hri b)
  le_inf a _ _ hab hac :=
    Eq.trans_le (hri a).symm (r.monotone (le_inf (ι.monotone hab) (ι.monotone hac)))
theorem grid_orderDimLeTwo_and_retract_lattice :
    (∀ p : ℕ × ℕ, IsOrderDimLeTwo (SimplexGrid p)) ∧
    (∀ s : ℕ ⊕ (ℕ × ℕ), IsOrderDimLeTwo (Delta2PrimeCarrier s)) ∧
    (∀ {K P : Type*} [PartialOrder K] [PartialOrder P],
      (K ↪o P) → IsOrderDimLeTwo P → IsOrderDimLeTwo K) ∧
    (∀ (p : ℕ × ℕ) (f : SimplexGrid p →o SimplexGrid p),
      (∃ L : Lattice (EventualCore f), ∀ x y : EventualCore f, @LE.le _ L.toLE x y ↔ x ≤ y) ∧
      IsOrderDimLeTwo (EventualCore f)) ∧
    (∃ e : SimplexGrid (2, 2) →o SimplexGrid (2, 2),
      e.comp e = e ∧
      ∃ a b : EventualCore e, ¬ (∀ k, ∃ y, (e^[k]) y = a.1 ⊔ b.1)) := by
  sorry
noncomputable def banaschewskiRetraction {K P : Type*} [Lattice K] [OrderBot K] [Fintype K]
    [PartialOrder P] (ι : K ↪o P) : P →o K where
  toFun p :=
    (@Finset.filter K (fun k => ι k ≤ p) (fun _ => Classical.dec _) Finset.univ).sup id
  monotone' _ _ hp :=
    Finset.sup_mono fun _ hk =>
      letI := fun a : K => Classical.dec (ι a ≤ _)
      (@Finset.mem_filter K _ (fun _ => Classical.dec _) _ _).mpr
        ⟨Finset.mem_univ _,
          le_trans ((@Finset.mem_filter K _ (fun _ => Classical.dec _) _ _).mp hk).2 hp⟩
structure PlanarLatticeAut : Type where
  rank : ℕ
  lat : Lattice (Fin (rank + 1))
  dim : @IsOrderDimLeTwo (Fin (rank + 1)) lat.toPartialOrder
  aut : @OrderIso (Fin (rank + 1)) (Fin (rank + 1)) lat.toLE lat.toLE
def PlanarLatticeAutRel (X Y : PlanarLatticeAut) : Prop :=
  ∃ φ : @OrderIso (Fin (X.rank + 1)) (Fin (Y.rank + 1)) X.lat.toLE Y.lat.toLE,
    ∀ a : Fin (X.rank + 1), φ (X.aut a) = Y.aut (φ a)
def PlanarLatticeAutClass : Type :=
  Quot PlanarLatticeAutRel
def CoreRepresents {P : Type*} [PartialOrder P] (f : P →o P)
    (c : PlanarLatticeAutClass) : Prop :=
  ∃ X : PlanarLatticeAut,
    Quot.mk PlanarLatticeAutRel X = c ∧
      ∃ φ : @OrderIso (EventualCore f) (Fin (X.rank + 1)) inferInstance X.lat.toLE,
        ∀ x : EventualCore f, φ (eventualCoreMap f x) = X.aut (φ x)
theorem banaschewski_retraction_and_grid_realization :
    (∀ (K P : Type*) [Lattice K] [OrderBot K] [Fintype K] [PartialOrder P]
      (ι : K ↪o P) (k : K),
      banaschewskiRetraction ι (ι k) = k) ∧
    (∀ (K : Type*) [PartialOrder K] [Fintype K] [Nonempty K],
      (∃ (p : ℕ × ℕ) (ι : K →o SimplexGrid p) (r : SimplexGrid p →o K),
        ∀ k : K, r (ι k) = k) ↔
      ((∃ L : Lattice K, ∀ x y : K, @LE.le K L.toLE x y ↔ x ≤ y) ∧ IsOrderDimLeTwo K)) ∧
    (∀ X : PlanarLatticeAut,
      ∃ f : SimplexGrid (X.rank, X.rank) →o SimplexGrid (X.rank, X.rank),
        CoreRepresents f (Quot.mk PlanarLatticeAutRel X)) := by
  sorry
structure PlanarLatCat : Type where
  rank : ℕ
  lat : Lattice (Fin (rank + 1))
  dim : @IsOrderDimLeTwo (Fin (rank + 1)) lat.toPartialOrder
instance : CategoryTheory.SmallCategory PlanarLatCat where
  Hom A B :=
    @OrderHom (Fin (A.rank + 1)) (Fin (B.rank + 1))
      A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder
  id A := @OrderHom.id (Fin (A.rank + 1)) A.lat.toPartialOrder.toPreorder
  comp {A B C} f g :=
    @OrderHom.comp (Fin (A.rank + 1)) (Fin (B.rank + 1)) (Fin (C.rank + 1))
      A.lat.toPartialOrder.toPreorder B.lat.toPartialOrder.toPreorder
      C.lat.toPartialOrder.toPreorder g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
theorem karoubi_delta2_equiv_planarLatCat :
    Nonempty (Equivalence PlanarLatCat
      (CategoryTheory.Idempotents.Karoubi Delta2)) ∧
    Nonempty (Equivalence PlanarLatCat
      (CategoryTheory.Idempotents.Karoubi Delta2Prime)) ∧
    (∃ Ψ : CatTrace PlanarLatCat ≃ CatTrace Delta2,
      ∀ e : CatEndo PlanarLatCat,
        ∃ g : SimplexGrid (e.1.rank, e.1.rank) →o SimplexGrid (e.1.rank, e.1.rank),
          Ψ (traceMap PlanarLatCat e) = traceMap Delta2 ⟨⟨(e.1.rank, e.1.rank)⟩, g⟩ ∧
          @CoreAutEquiv _ (Fin (e.1.rank + 1)) _ e.1.lat.toPartialOrder g e.2) := by
  sorry
def IsJoinIrred {L : Type*} [Lattice L] (j : L) : Prop :=
  (∃ x : L, x < j) ∧ ∀ a b : L, a ⊔ b = j → a = j ∨ b = j
def IsMeetIrred {L : Type*} [Lattice L] (m : L) : Prop :=
  (∃ x : L, m < x) ∧ ∀ a b : L, a ⊓ b = m → a = m ∨ b = m
def IsFinJoinOf {L : Type*} [Lattice L] (S : Set L) (x : L) : Prop :=
  (∀ y : L, x ≤ y) ∨ ∃ (T : Finset L) (hT : T.Nonempty), (∀ t ∈ T, t ∈ S) ∧ T.sup' hT id = x
abbrev JoinClosureSub {L : Type*} [Lattice L] (S : Set L) :=
  { x : L // IsFinJoinOf S x }
theorem joinClosure_strict_factorization (L : Type*) [Lattice L] [Finite L] [Nonempty L]
    (f : L →o L) :
    (∀ x : L, IsFinJoinOf { j : L | IsJoinIrred j } x) ∧
    Nonempty (JoinClosureSub (Set.range f)) ∧
    (∃ lat : Lattice (JoinClosureSub (Set.range f)),
      ∀ a b : JoinClosureSub (Set.range f), @LE.le _ lat.toLE a b ↔ a ≤ b) ∧
    (IsOrderDimLeTwo L → IsOrderDimLeTwo (JoinClosureSub (Set.range f))) ∧
    (∃ (u : L →o JoinClosureSub (Set.range f)) (v : JoinClosureSub (Set.range f) →o L),
      v.comp u = f) ∧
    ((∃ x : L, ¬ IsFinJoinOf (Set.range f) x) ↔
      ∃ j : L, IsJoinIrred j ∧ j ∉ Set.range f) := by
  sorry
theorem strictMono_joinIrred_automorphism_iff :
    (∀ (L : Type*) [Lattice L] [Finite L] (f : L →o L),
      (StrictMono f ∧ ∀ j : L, IsJoinIrred j → j ∈ Set.range f) ↔ Function.Bijective f) ∧
    (∃ f : SimplexGrid (1, 1) →o SimplexGrid (1, 1), StrictMono f ∧ ¬ Function.Bijective f) ∧
    (∃ (L : Lattice (Fin 9)),
      @IsOrderDimLeTwo (Fin 9) L.toPartialOrder ∧
      ∃ f : @OrderHom (Fin 9) (Fin 9) L.toPreorder L.toPreorder,
        (∀ j : Fin 9, @IsJoinIrred (Fin 9) L j → j ∈ Set.range f) ∧
        (∀ m : Fin 9, @IsMeetIrred (Fin 9) L m → m ∈ Set.range f) ∧
        ¬ Function.Bijective f) := by
  sorry
abbrev CoverContract {L : Type*} (y : L) :=
  { z : L // z ≠ y }
def CoverContractLE {L : Type*} [LE L] (x y : L) (u v : CoverContract y) : Prop :=
  u.1 ≤ v.1 ∨ (u.1 ≤ y ∧ x ≤ v.1)
abbrev coverContractPartialOrder {L : Type*} [PartialOrder L] {x y : L} (hxy : x ⋖ y) :
    PartialOrder (CoverContract y) where
  le := CoverContractLE x y
  lt u v := CoverContractLE x y u v ∧ ¬ CoverContractLE x y v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Or.inl le_rfl
  le_trans _ _ _ h₁ h₂ :=
    h₁.elim
      (fun h₁ => h₂.elim (fun h₂ => Or.inl (le_trans h₁ h₂))
        (fun h₂ => Or.inr ⟨le_trans h₁ h₂.1, h₂.2⟩))
      (fun h₁ => h₂.elim (fun h₂ => Or.inr ⟨h₁.1, le_trans h₁.2 h₂⟩)
        (fun h₂ => Or.inr ⟨h₁.1, h₂.2⟩))
  le_antisymm u v h₁ h₂ := Subtype.ext (
    h₁.elim
      (fun h₁ => h₂.elim (fun h₂ => le_antisymm h₁ h₂)
        (fun h₂ =>
          have hvx : v.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne (le_trans h₂.2 h₁) (Ne.symm hne)) (lt_of_le_of_ne h₂.1 v.2)
          le_antisymm (hvx ▸ h₁) (hvx ▸ h₂.2)))
      (fun h₁ => h₂.elim
        (fun h₂ =>
          have hux : u.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne (le_trans h₁.2 h₂) (Ne.symm hne)) (lt_of_le_of_ne h₁.1 u.2)
          le_antisymm (hux ▸ h₁.2) (hux ▸ h₂))
        (fun h₂ =>
          have hux : u.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne h₂.2 (Ne.symm hne)) (lt_of_le_of_ne h₁.1 u.2)
          have hvx : v.1 = x := Classical.byContradiction fun hne =>
            hxy.2 (lt_of_le_of_ne h₁.2 (Ne.symm hne)) (lt_of_le_of_ne h₂.1 v.2)
          hux.trans hvx.symm)))
theorem planar_coverContraction_lattice_and_dim (L : Type*) [Lattice L] [Fintype L]
    (hdim : IsOrderDimLeTwo L) {x y : L} (hxy : x ⋖ y) :
    Nat.card (CoverContract y) + 1 = Fintype.card L ∧
    (∃ lat : Lattice (CoverContract y),
      lat.toPartialOrder = coverContractPartialOrder hxy) ∧
    @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy) ∧
    (∀ f : L →o L, f x = f y →
      ∃ (p : @OrderHom L (CoverContract y) _ (coverContractPartialOrder hxy).toPreorder)
        (h : @OrderHom (CoverContract y) L (coverContractPartialOrder hxy).toPreorder _),
        ∀ z : L, h (p z) = f z) := by
  sorry
abbrev BoolCube3 : Type :=
  Fin 2 × Fin 2 × Fin 2
theorem boolCube3_coverContraction_dichotomy :
    ¬ IsOrderDimLeTwo BoolCube3 ∧
    Nat.card { pq : BoolCube3 × BoolCube3 // pq.1 ⋖ pq.2 } = 12 ∧
    Nat.card { pq : BoolCube3 × BoolCube3 // pq.1 ⋖ pq.2 ∧ (pq.1 = ⊥ ∨ pq.2 = ⊤) } = 6 ∧
    (∀ (x y : BoolCube3) (hxy : x ⋖ y),
      ((∃ lat : Lattice (CoverContract y),
          lat.toPartialOrder = coverContractPartialOrder hxy) ↔ (x = ⊥ ∨ y = ⊤)) ∧
      ((x = ⊥ ∨ y = ⊤) →
        @IsOrderDimLeTwo (CoverContract y) (coverContractPartialOrder hxy))) := by
  sorry
theorem mathoverflow_485521 :
    ∃ (Φ₂ : CatTrace Delta2 ≃ PlanarLatticeAutClass)
      (Φ₂' : CatTrace Delta2Prime ≃ PlanarLatticeAutClass),
      (∀ e : CatEndo Delta2,
        CoreRepresents (e.2 : SimplexGrid e.1.dims →o SimplexGrid e.1.dims)
          (Φ₂ (traceMap Delta2 e))) ∧
      (∀ e₁ e₂ : CatEndo Delta2,
        traceMap Delta2 e₁ = traceMap Delta2 e₂ ↔
          CoreAutEquiv (e₁.2 : SimplexGrid e₁.1.dims →o SimplexGrid e₁.1.dims)
            (e₂.2 : SimplexGrid e₂.1.dims →o SimplexGrid e₂.1.dims)) ∧
      (∀ e' : CatEndo Delta2Prime,
        CoreRepresents (e'.2 : Delta2PrimeCarrier e'.1.shape →o Delta2PrimeCarrier e'.1.shape)
          (Φ₂' (traceMap Delta2Prime e'))) ∧
      (∀ e₁' e₂' : CatEndo Delta2Prime,
        traceMap Delta2Prime e₁' = traceMap Delta2Prime e₂' ↔
          CoreAutEquiv (e₁'.2 : Delta2PrimeCarrier e₁'.1.shape →o Delta2PrimeCarrier e₁'.1.shape)
            (e₂'.2 : Delta2PrimeCarrier e₂'.1.shape →o Delta2PrimeCarrier e₂'.1.shape)) ∧
      Function.Bijective (traceFunctor inclDelta2) ∧
      (∀ z : CatTrace Delta2, Φ₂' (traceFunctor inclDelta2 z) = Φ₂ z) ∧
      (∀ (A : Delta2) (f : A ⟶ A),
        ∃ r : ℕ, 1 ≤ r ∧
          (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r).comp
            (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r) =
            iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r ∧
          traceMap Delta2 ⟨A, f⟩ =
            traceMap Delta2 ⟨A, ((f : SimplexGrid A.dims →o SimplexGrid A.dims).comp
              (iterOrderHom (f : SimplexGrid A.dims →o SimplexGrid A.dims) r) : A ⟶ A)⟩) := by
  sorry
theorem tarski_fixedLattice_and_simplex_split_injection :
    (∀ (L : Type) [Lattice L] [Finite L] [Nonempty L] (f : L →o L),
      Nonempty { x : L // f x = x } ∧
      (∃ lat : Lattice { x : L // f x = x },
        ∀ u v : { x : L // f x = x }, @LE.le _ lat.toLE u v ↔ u ≤ v) ∧
      (IsOrderDimLeTwo L → IsOrderDimLeTwo { x : L // f x = x })) ∧
    (∃ (τ : CatTrace Delta2 → CatTrace Delta2) (fc : CatTrace Delta2 → ℕ+),
      (∀ z : CatTrace Delta2, τ (τ z) = τ z) ∧
      (∀ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
        (fc (traceMap Delta2 ⟨⟨(n, m)⟩, f⟩) : ℕ) =
          Nat.card { x : SimplexGrid (n, m) // f x = x } ∧
        (τ (traceMap Delta2 ⟨⟨(n, m)⟩, f⟩) = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ↔
          eventualCoreMap f = OrderHom.id)) ∧
      (∀ e : CatEndo SimplexCat,
        (fc (traceFunctor simplexToDelta2 (traceMap SimplexCat e)) : ℕ) = simplexFixCard e.2) ∧
      Function.Surjective fc ∧
      ¬ Function.Injective fc) ∧
    Function.Injective (traceFunctor simplexToDelta2) ∧
    Function.Injective (traceFunctor simplexToDelta2Prime) := by
  sorry
def gridSwap (n : ℕ) : SimplexGrid (n, n) ≃o SimplexGrid (n, n) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := and_comm
theorem grid_aut_card_and_prodSimplex_sym2 :
    (∀ n m : ℕ,
      Nat.card (SimplexGrid (n, m) ≃o SimplexGrid (n, m)) =
        if n = m ∧ 1 ≤ n then 2 else 1) ∧
    (∀ (n : ℕ) (σ : SimplexGrid (n, n) ≃o SimplexGrid (n, n)),
      σ = OrderIso.refl (SimplexGrid (n, n)) ∨ σ = gridSwap n) ∧
    (∀ n m n' m' : ℕ,
      Nonempty (SimplexGrid (n, m) ≃o SimplexGrid (n', m')) ↔
        s(n, m) = s(n', m')) ∧
    (∃ (Ψ : CatTrace (SimplexCat × SimplexCat) ≃ ℕ+ × ℕ+)
       (ι : Sym2 ℕ+ → CatTrace Delta2),
      (∀ e : CatEndo (SimplexCat × SimplexCat),
        ((Ψ (traceMap (SimplexCat × SimplexCat) e)).1 : ℕ) = simplexFixCard e.2.1 ∧
        ((Ψ (traceMap (SimplexCat × SimplexCat) e)).2 : ℕ) = simplexFixCard e.2.2) ∧
      Function.Injective ι ∧
      ¬ Function.Surjective ι ∧
      (∀ w : CatTrace (SimplexCat × SimplexCat),
        traceFunctor prodSimplexToDelta2 w = ι s((Ψ w).1, (Ψ w).2))) := by
  sorry
def gridFinEquiv (n m : ℕ) :
    SimplexGrid (n, m) ≃ Fin (n * m + n + m + 1) :=
  finProdFinEquiv.trans (finCongr (Nat.succ_mul_succ n m))
def delta2ToFinPos : CategoryTheory.Functor Delta2 FinPosCat where
  obj A :=
    { rank := A.dims.1 * A.dims.2 + A.dims.1 + A.dims.2
      ord := PartialOrder.lift (gridFinEquiv A.dims.1 A.dims.2).symm
        (gridFinEquiv A.dims.1 A.dims.2).symm.injective }
  map {A B} f :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let eB := gridFinEquiv B.dims.1 B.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    let pB : PartialOrder _ := PartialOrder.lift eB.symm eB.symm.injective
    @OrderHom.mk _ _ pA.toPreorder pB.toPreorder
      (fun k => eB ((show SimplexGrid A.dims →o SimplexGrid B.dims from f) (eA.symm k)))
      (fun _ _ hab =>
        show eB.symm (eB _) ≤ eB.symm (eB _) from
          le_trans (le_of_eq (eB.symm_apply_apply _))
            (le_trans ((show SimplexGrid A.dims →o SimplexGrid B.dims from f).monotone hab)
              (le_of_eq (eB.symm_apply_apply _).symm)))
  map_id A :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    @OrderHom.ext _ _ pA.toPreorder pA.toPreorder _ _ (funext fun k => eA.apply_symm_apply k)
  map_comp {A B C} _ g :=
    let eA := gridFinEquiv A.dims.1 A.dims.2
    let eB := gridFinEquiv B.dims.1 B.dims.2
    let eC := gridFinEquiv C.dims.1 C.dims.2
    let pA : PartialOrder _ := PartialOrder.lift eA.symm eA.symm.injective
    let pC : PartialOrder _ := PartialOrder.lift eC.symm eC.symm.injective
    @OrderHom.ext _ _ pA.toPreorder pC.toPreorder _ _ (funext fun _ =>
      congrArg eC (congrArg (show SimplexGrid B.dims →o SimplexGrid C.dims from g)
        (eB.symm_apply_apply _).symm))
def boundedCrown6Coord : Fin 6 → SimplexGrid (2, 2)
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (2, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)
def boundedCrown6LE (a b : Fin 6) : Prop :=
  boundedCrown6Coord a ≤ boundedCrown6Coord b
abbrev boundedCrown6Order : PartialOrder (Fin 6) where
  le := boundedCrown6LE
  lt a b := boundedCrown6LE a b ∧ ¬ boundedCrown6LE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := le_refl (boundedCrown6Coord a)
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ :=
    have heq : boundedCrown6Coord a = boundedCrown6Coord b := le_antisymm h₁ h₂
    Fin.ext (
      match a, b, heq with
      | ⟨0, _⟩, ⟨0, _⟩, _ => rfl | ⟨1, _⟩, ⟨1, _⟩, _ => rfl | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
      | ⟨3, _⟩, ⟨3, _⟩, _ => rfl | ⟨4, _⟩, ⟨4, _⟩, _ => rfl | ⟨5, _⟩, ⟨5, _⟩, _ => rfl
      | ⟨0, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨0, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨1, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨1, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨1, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.zero_ne_one)
      | ⟨1, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨1, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨2, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨2, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨2, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨2, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.zero_ne_one)
      | ⟨2, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1).symm
      | ⟨3, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨3, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.one_ne_zero)
      | ⟨3, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨3, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨3, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨4, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨4, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1)
      | ⟨4, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.one_ne_zero)
      | ⟨4, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨4, _⟩, ⟨5, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.zero_ne_one (Nat.succ.inj hh))
      | ⟨5, _⟩, ⟨0, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨1, _⟩, h => absurd (congrArg (fun p => p.2.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨2, _⟩, h => absurd (congrArg (fun p => p.1.1) h) (Nat.succ_ne_zero 1)
      | ⟨5, _⟩, ⟨3, _⟩, h => absurd (congrArg (fun p => p.2.1) h)
          (fun hh => Nat.one_ne_zero (Nat.succ.inj hh))
      | ⟨5, _⟩, ⟨4, _⟩, h => absurd (congrArg (fun p => p.1.1) h)
          (fun hh => Nat.one_ne_zero (Nat.succ.inj hh)))
theorem delta2_to_finPos_trace_injective_and_obstructions :
    Function.Injective (traceFunctor delta2ToFinPos) ∧
    (∀ w : CatTrace FinPosCat,
      w ∈ Set.range (traceFunctor delta2ToFinPos) ↔
        ∃ (X : PlanarLatticeAut),
          w = traceMap FinPosCat ⟨⟨X.rank, X.lat.toPartialOrder⟩,
            @OrderHom.mk _ _ X.lat.toPreorder X.lat.toPreorder X.aut
              (fun _ _ h => X.aut.map_rel_iff.mpr h)⟩) ∧
    ((∃ bot top : Fin 6, ∀ u : Fin 6,
        boundedCrown6LE bot u ∧ boundedCrown6LE u top) ∧
      @IsOrderDimLeTwo (Fin 6) boundedCrown6Order ∧
      ¬ (∃ lat : Lattice (Fin 6), lat.toPartialOrder = boundedCrown6Order) ∧
      traceMap FinPosCat ⟨⟨5, boundedCrown6Order⟩, 𝟙 _⟩ ∉
        Set.range (traceFunctor delta2ToFinPos) ∧
      (∀ (Q : Type) [Fintype Q] (po : PartialOrder Q),
        Fintype.card Q ≤ 5 →
        (∃ bot top : Q, ∀ u : Q, @LE.le Q po.toLE bot u ∧ @LE.le Q po.toLE u top) →
        ∃ lat : Lattice Q, lat.toPartialOrder = po)) ∧
    (∃ A : FinPosCat, A.rank = 7 ∧
      Nonempty (@OrderIso (Fin (A.rank + 1)) BoolCube3 A.ord.toLE _) ∧
      (∃ lat : Lattice (Fin (A.rank + 1)), lat.toPartialOrder = A.ord) ∧
      ¬ @IsOrderDimLeTwo (Fin (A.rank + 1)) A.ord ∧
      traceMap FinPosCat ⟨A, 𝟙 A⟩ ∉ Set.range (traceFunctor delta2ToFinPos)) := by
  sorry
inductive DiamondLattice (k : ℕ) : Type
  | bot : DiamondLattice k
  | atom : Fin k → DiamondLattice k
  | top : DiamondLattice k
def diamondLE {k : ℕ} : DiamondLattice k → DiamondLattice k → Prop
  | .bot, _ => True
  | _, .top => True
  | .atom i, .atom j => i = j
  | .atom _, .bot => False
  | .top, .bot => False
  | .top, .atom _ => False
def diamondSup {k : ℕ} : DiamondLattice k → DiamondLattice k → DiamondLattice k
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .atom i, .atom j => if i = j then .atom i else .top
def diamondInf {k : ℕ} : DiamondLattice k → DiamondLattice k → DiamondLattice k
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .atom i, .atom j => if i = j then .atom i else .bot
instance (k : ℕ) : Lattice (DiamondLattice k) where
  le := diamondLE
  lt a b := diamondLE a b ∧ ¬ diamondLE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := match a with | .bot => trivial | .atom _ => rfl | .top => trivial
  le_trans a b c h₁ h₂ :=
    match a, b, c, h₁, h₂ with
    | .bot, _, _, _, _ => trivial
    | .atom _, _, .top, _, _ => trivial
    | .top, _, .top, _, _ => trivial
    | .atom _, .atom _, .atom _, h₁, h₂ => h₁.trans h₂
    | .atom _, .bot, _, h₁, _ => False.elim h₁
    | .atom _, .top, .bot, _, h₂ => False.elim h₂
    | .atom _, .top, .atom _, _, h₂ => False.elim h₂
    | .top, .bot, _, h₁, _ => False.elim h₁
    | .top, .atom _, _, h₁, _ => False.elim h₁
  le_antisymm a b h₁ h₂ :=
    match a, b, h₁, h₂ with
    | .bot, .bot, _, _ => rfl
    | .top, .top, _, _ => rfl
    | .atom _, .atom _, h₁, _ => congrArg DiamondLattice.atom h₁
    | .bot, .atom _, _, h₂ => False.elim h₂
    | .bot, .top, _, h₂ => False.elim h₂
    | .atom _, .bot, h₁, _ => False.elim h₁
    | .atom _, .top, _, h₂ => False.elim h₂
    | .top, .bot, h₁, _ => False.elim h₁
    | .top, .atom _, h₁, _ => False.elim h₁
  sup := diamondSup
  le_sup_left a b :=
    match a, b with
    | .bot, _ => trivial
    | .top, .bot => trivial | .top, .atom _ => trivial | .top, .top => trivial
    | .atom _, .bot => rfl | .atom _, .top => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom i) z) _ _ (if_pos h) rfl)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom i) z) _ _ (if_neg h) trivial)
  le_sup_right a b :=
    match a, b with
    | .bot, .bot => trivial | .bot, .atom _ => rfl | .bot, .top => trivial
    | .atom _, .bot => trivial | .top, .bot => trivial
    | .top, .atom _ => trivial | .top, .top => trivial | .atom _, .top => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom j) z) _ _ (if_pos h) h.symm)
          (fun h => @Eq.substr _ (fun z => diamondLE (.atom j) z) _ _ (if_neg h) trivial)
  sup_le a b c ha hb :=
    match a, b, c, ha, hb with
    | .bot, _, _, _, hb => hb
    | .atom _, .bot, _, ha, _ => ha
    | .top, .bot, _, ha, _ => ha
    | .top, .atom _, _, ha, _ => ha
    | .top, .top, _, ha, _ => ha
    | .atom _, .top, _, _, hb => hb
    | .atom i, .atom j, .top, _, _ =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z .top) _ _ (if_pos h) trivial)
          (fun h => @Eq.substr _ (fun z => diamondLE z .top) _ _ (if_neg h) trivial)
    | .atom _, .atom _, .bot, ha, _ => False.elim ha
    | .atom _, .atom _, .atom l, ha, hb =>
        @Eq.substr _ (fun z => diamondLE z (.atom l)) _ _ (if_pos (Eq.trans ha hb.symm)) ha
  inf := diamondInf
  inf_le_left a b :=
    match a, b with
    | .bot, .top => trivial | .atom _, .top => rfl | .top, .top => trivial
    | .top, .bot => trivial | .top, .atom _ => trivial
    | .bot, .bot => trivial | .bot, .atom _ => trivial
    | .atom _, .bot => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom i)) _ _ (if_pos h) rfl)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom i)) _ _ (if_neg h) trivial)
  inf_le_right a b :=
    match a, b with
    | .bot, .top => trivial | .atom _, .top => trivial | .top, .top => trivial
    | .top, .bot => trivial | .top, .atom _ => rfl
    | .bot, .bot => trivial | .bot, .atom _ => trivial
    | .atom _, .bot => trivial
    | .atom i, .atom j =>
        dite (i = j)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom j)) _ _ (if_pos h) h)
          (fun h => @Eq.substr _ (fun z => diamondLE z (.atom j)) _ _ (if_neg h) trivial)
  le_inf c a b ha hb :=
    match c, a, b, ha, hb with
    | _, .top, _, _, hb => hb
    | _, .bot, .top, ha, _ => ha
    | _, .atom _, .top, ha, _ => ha
    | _, .bot, .bot, ha, _ => ha
    | _, .bot, .atom _, ha, _ => ha
    | _, .atom _, .bot, _, hb => hb
    | .bot, .atom _, .atom _, _, _ => trivial
    | .top, .atom _, .atom _, ha, _ => False.elim ha
    | .atom l, .atom _, .atom _, ha, hb =>
        @Eq.substr _ (fun z => diamondLE (.atom l) z) _ _ (if_pos (Eq.trans ha.symm hb)) ha
def HasDiamondCore (k : ℕ) (z : CatTrace Delta2) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧
    Nonempty (EventualCore f ≃o DiamondLattice k)
theorem diamond_cayley_and_partition_fiber :
    (∀ k : ℕ,
      Nat.card (DiamondLattice k) = k + 2 ∧
      IsOrderDimLeTwo (DiamondLattice k) ∧
      (∃ φ : Equiv.Perm (Fin k) ≃ (DiamondLattice k ≃o DiamondLattice k),
        ∀ (π₁ π₂ : Equiv.Perm (Fin k)) (x : DiamondLattice k),
          φ (π₁ * π₂) x = φ π₁ (φ π₂ x)) ∧
      Nat.card (DiamondLattice k ≃o DiamondLattice k) = Nat.factorial k) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      ∃ ρ : G → (DiamondLattice (Fintype.card G) ≃o DiamondLattice (Fintype.card G)),
        Function.Injective ρ ∧ ρ 1 = OrderIso.refl _ ∧
        ∀ (g h : G) (x : DiamondLattice (Fintype.card G)), ρ (g * h) x = ρ g (ρ h x)) ∧
    (∀ k : ℕ, Nonempty ({ z : CatTrace Delta2 // HasDiamondCore k z } ≃ Nat.Partition k)) := by
  sorry
def planarPeriodBound (k : ℕ) : ℕ :=
  k.primeFactors.sum (fun p => p ^ k.factorization p - 1)
def IsRealizableGridPeriod (n m k : ℕ) : Prop :=
  ∃ (f : SimplexGrid (n, m) →o SimplexGrid (n, m))
    (σ : EventualCore f ≃o EventualCore f),
    (∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧ orderOf σ.toEquiv = k
theorem grid_trace_period_spectrum_iff :
    (∀ n m k : ℕ,
      IsRealizableGridPeriod n m k ↔ 1 ≤ k ∧ planarPeriodBound k ≤ min n m) ∧
    (∀ {p a : ℕ}, p.Prime → 1 ≤ a → planarPeriodBound (p ^ a) = p ^ a - 1) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      planarPeriodBound (a * b) = planarPeriodBound a + planarPeriodBound b) ∧
    (∀ k : ℕ, IsRealizableGridPeriod 3 3 k ↔ k ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) ∧
    (∀ k : ℕ, IsRealizableGridPeriod 5 5 k ↔ k ∈ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ)) := by
  sorry
def gridDualFunctor : CategoryTheory.Functor Delta2 Delta2 where
  obj A := A
  map {A B} f :=
    let fh : SimplexGrid A.dims →o SimplexGrid B.dims := f
    { toFun := fun p =>
        let q := fh (p.1.rev, p.2.rev)
        (q.1.rev, q.2.rev)
      monotone' := fun _ _ h =>
        let hq := fh.monotone ⟨Fin.rev_le_rev.mpr h.1, Fin.rev_le_rev.mpr h.2⟩
        ⟨Fin.rev_le_rev.mpr hq.1, Fin.rev_le_rev.mpr hq.2⟩ }
  map_id _ :=
    OrderHom.ext _ _ (funext fun p => Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
  map_comp {A B C} f g :=
    let fh : SimplexGrid A.dims →o SimplexGrid B.dims := f
    let gh : SimplexGrid B.dims →o SimplexGrid C.dims := g
    OrderHom.ext _ _ (funext fun p =>
      let q := fh (p.1.rev, p.2.rev)
      let hq : (q.1.rev.rev, q.2.rev.rev) = q := Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)
      congrArg (fun r : SimplexGrid C.dims => (r.1.rev, r.2.rev)) (congrArg gh hq.symm))
def traceDual : CatTrace Delta2 → CatTrace Delta2 :=
  traceFunctor gridDualFunctor
def HasCoreCard (z : CatTrace Delta2) (N : ℕ) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧ Nat.card (EventualCore f) = N
def HasCorePeriod (z : CatTrace Delta2) (k : ℕ) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m))
    (σ : EventualCore f ≃o EventualCore f),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧
      (∀ x : EventualCore f, σ x = eventualCoreMap f x) ∧
      orderOf σ.toEquiv = k
def HasTrivialCoreAut (z : CatTrace Delta2) : Prop :=
  ∃ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
    z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ ∧ eventualCoreMap f = OrderHom.id
theorem trace_duality_involution_and_threshold :
    Function.Involutive traceDual ∧
    (∀ (A : Delta2) (f : A ⟶ A),
      ∃ φ : (EventualCore (f : SimplexGrid A.dims →o SimplexGrid A.dims))ᵒᵈ ≃o
          EventualCore (gridDualFunctor.map f : SimplexGrid A.dims →o SimplexGrid A.dims),
        ∀ u : (EventualCore (f : SimplexGrid A.dims →o SimplexGrid A.dims))ᵒᵈ,
          φ ((eventualCoreMap (f : SimplexGrid A.dims →o SimplexGrid A.dims)).dual u) =
            eventualCoreMap (gridDualFunctor.map f : SimplexGrid A.dims →o SimplexGrid A.dims)
              (φ u)) ∧
    (∀ (z : CatTrace Delta2) (N k : ℕ),
      (HasCoreCard (traceDual z) N ↔ HasCoreCard z N) ∧
      (HasCorePeriod (traceDual z) k ↔ HasCorePeriod z k)) ∧
    (∀ (A : Delta2) (f : A ⟶ A),
      Nat.card { p : SimplexGrid A.dims //
          (show SimplexGrid A.dims →o SimplexGrid A.dims from gridDualFunctor.map f) p = p } =
        Nat.card { p : SimplexGrid A.dims //
          (show SimplexGrid A.dims →o SimplexGrid A.dims from f) p = p }) ∧
    (∀ (z : CatTrace Delta2) (N : ℕ), HasCoreCard z N → N ≤ 4 → traceDual z = z) ∧
    (∃ z₁ z₂ : CatTrace Delta2,
      HasCoreCard z₁ 5 ∧ HasCorePeriod z₁ 1 ∧ traceDual z₁ ≠ z₁ ∧
      HasCoreCard z₂ 5 ∧ HasCorePeriod z₂ 2 ∧ traceDual z₂ ≠ z₂) := by
  sorry
def gridCoalesce {n₁ m₁ n₂ m₂ : ℕ}
    (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
    (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)) :
    SimplexGrid (n₁ + n₂, m₁ + m₂) →o SimplexGrid (n₁ + n₂, m₁ + m₂) where
  toFun p :=
    if h : n₁ ≤ p.1.1 ∧ m₁ ≤ p.2.1 then
      let q := f₂ (⟨p.1.1 - n₁, Nat.sub_lt_left_of_lt_add h.1
          (Nat.lt_of_lt_of_eq p.1.2 (Nat.add_assoc n₁ n₂ 1))⟩,
        ⟨p.2.1 - m₁, Nat.sub_lt_left_of_lt_add h.2
          (Nat.lt_of_lt_of_eq p.2.2 (Nat.add_assoc m₁ m₂ 1))⟩)
      (⟨n₁ + q.1.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.1.2 n₁)
          (Nat.add_assoc n₁ n₂ 1).symm⟩,
        ⟨m₁ + q.2.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2.2 m₁)
          (Nat.add_assoc m₁ m₂ 1).symm⟩)
    else
      let q := f₁ (⟨min p.1.1 n₁, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        ⟨min p.2.1 m₁, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (⟨q.1.1, Nat.lt_of_lt_of_le q.1.2 (Nat.succ_le_succ (Nat.le_add_right n₁ n₂))⟩,
        ⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 (Nat.succ_le_succ (Nat.le_add_right m₁ m₂))⟩)
  monotone' a b hab :=
    let ha1 : a.1.1 ≤ b.1.1 := hab.1
    let ha2 : a.2.1 ≤ b.2.1 := hab.2
    dite (n₁ ≤ a.1.1 ∧ m₁ ≤ a.2.1)
      (fun ha =>
        have hb : n₁ ≤ b.1.1 ∧ m₁ ≤ b.2.1 := ⟨Nat.le_trans ha.1 ha1, Nat.le_trans ha.2 ha2⟩
        have hq := f₂.monotone (show
          (⟨a.1.1 - n₁, _⟩, ⟨a.2.1 - m₁, _⟩) ≤ (⟨b.1.1 - n₁, _⟩, ⟨b.2.1 - m₁, _⟩) from
          ⟨Fin.le_def.mpr (Nat.sub_le_sub_right ha1 n₁),
            Fin.le_def.mpr (Nat.sub_le_sub_right ha2 m₁)⟩)
        @Eq.substr _ (fun x => x ≤ _) _ _ (dif_pos ha)
          (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_pos hb)
            ⟨Fin.le_def.mpr (Nat.add_le_add_left hq.1 n₁),
              Fin.le_def.mpr (Nat.add_le_add_left hq.2 m₁)⟩))
      (fun ha =>
        dite (n₁ ≤ b.1.1 ∧ m₁ ≤ b.2.1)
          (fun hb =>
            @Eq.substr _ (fun x => x ≤ _) _ _ (dif_neg ha)
              (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_pos hb)
                ⟨Fin.le_def.mpr (Nat.le_trans (Nat.le_of_lt_succ (f₁ _).1.2)
                    (Nat.le_add_right n₁ _)),
                  Fin.le_def.mpr (Nat.le_trans (Nat.le_of_lt_succ (f₁ _).2.2)
                    (Nat.le_add_right m₁ _))⟩))
          (fun hb =>
            have hq := f₁.monotone (show
              (⟨min a.1.1 n₁, _⟩, ⟨min a.2.1 m₁, _⟩) ≤ (⟨min b.1.1 n₁, _⟩, ⟨min b.2.1 m₁, _⟩) from
              ⟨Fin.le_def.mpr (min_le_min_right n₁ ha1),
                Fin.le_def.mpr (min_le_min_right m₁ ha2)⟩)
            @Eq.substr _ (fun x => x ≤ _) _ _ (dif_neg ha)
              (@Eq.substr _ (fun y => _ ≤ y) _ _ (dif_neg hb) ⟨hq.1, hq.2⟩)))
def IsMonoidAtom {M : Type*} [Monoid M] (u : M) : Prop :=
  u ≠ 1 ∧ ∀ a b : M, u = a * b → a = 1 ∨ b = 1
def IsVerticallyIndecompPoset (K : Type*) [PartialOrder K] : Prop :=
  2 ≤ Nat.card K ∧
    ∀ c : K, (∀ x : K, x ≤ c ∨ c ≤ x) → (∀ x : K, c ≤ x) ∨ (∀ x : K, x ≤ c)
theorem coalescedSum_free_noncomm_monoid :
    ∃ inst : Monoid (CatTrace Delta2),
      letI : Monoid (CatTrace Delta2) := inst
      (1 : CatTrace Delta2) = traceMap Delta2 ⟨⟨(0, 0)⟩, 𝟙 _⟩ ∧
      (∀ {n₁ m₁ n₂ m₂ : ℕ}
          (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
          (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)),
        f₁ (Fin.last n₁, Fin.last m₁) = (Fin.last n₁, Fin.last m₁) →
        f₂ (0, 0) = (0, 0) →
        traceMap Delta2 ⟨⟨(n₁, m₁)⟩, f₁⟩ * traceMap Delta2 ⟨⟨(n₂, m₂)⟩, f₂⟩ =
          traceMap Delta2 ⟨⟨(n₁ + n₂, m₁ + m₂)⟩, gridCoalesce f₁ f₂⟩) ∧
      (∃ z₁ z₂ : CatTrace Delta2, z₁ * z₂ ≠ z₂ * z₁) ∧
      (∀ (z₁ z₂ : CatTrace Delta2) (N₁ N₂ : ℕ),
        HasCoreCard z₁ N₁ → HasCoreCard z₂ N₂ → HasCoreCard (z₁ * z₂) (N₁ + N₂ - 1)) ∧
      (∀ (z₁ z₂ : CatTrace Delta2) (k₁ k₂ : ℕ),
        HasCorePeriod z₁ k₁ → HasCorePeriod z₂ k₂ →
          HasCorePeriod (z₁ * z₂) (Nat.lcm k₁ k₂)) ∧
      (∀ (n₁ m₁ n₂ m₂ : ℕ)
          (f₁ : SimplexGrid (n₁, m₁) →o SimplexGrid (n₁, m₁))
          (f₂ : SimplexGrid (n₂, m₂) →o SimplexGrid (n₂, m₂)),
        f₁ (Fin.last n₁, Fin.last m₁) = (Fin.last n₁, Fin.last m₁) →
        f₂ (0, 0) = (0, 0) →
        Nat.card { p // gridCoalesce f₁ f₂ p = p } =
          Nat.card { p // f₁ p = p } + Nat.card { q // f₂ q = q } - 1) ∧
      (∀ z₁ z₂ : CatTrace Delta2,
        HasTrivialCoreAut (z₁ * z₂) ↔ HasTrivialCoreAut z₁ ∧ HasTrivialCoreAut z₂) ∧
      (traceDual 1 = 1 ∧
        ∀ z₁ z₂ : CatTrace Delta2, traceDual (z₁ * z₂) = traceDual z₂ * traceDual z₁) ∧
      (∀ z : CatTrace Delta2,
        IsMonoidAtom z ↔
          ∀ (n m : ℕ) (f : SimplexGrid (n, m) →o SimplexGrid (n, m)),
            z = traceMap Delta2 ⟨⟨(n, m)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f)) ∧
      Nonempty (FreeMonoid { u : CatTrace Delta2 // IsMonoidAtom u } ≃* CatTrace Delta2) := by
  sorry
noncomputable def traceCardCount (N : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 // HasCoreCard z N }
noncomputable def planarLatCardCount (N : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 // HasCoreCard z N ∧ HasTrivialCoreAut z }
noncomputable def indecompTraceCount (m : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 //
    HasCoreCard z (m + 1) ∧
      ∀ (n k : ℕ) (f : SimplexGrid (n, k) →o SimplexGrid (n, k)),
        z = traceMap Delta2 ⟨⟨(n, k)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f) }
noncomputable def indecompLatCount (m : ℕ) : ℕ :=
  Nat.card { z : CatTrace Delta2 //
    HasCoreCard z (m + 1) ∧ HasTrivialCoreAut z ∧
      ∀ (n k : ℕ) (f : SimplexGrid (n, k) →o SimplexGrid (n, k)),
        z = traceMap Delta2 ⟨⟨(n, k)⟩, f⟩ → IsVerticallyIndecompPoset (EventualCore f) }
noncomputable def gridTraceImageCard (n m : ℕ) : ℕ :=
  Nat.card (Set.range fun f : SimplexGrid (n, m) →o SimplexGrid (n, m) =>
    traceMap Delta2 ⟨⟨(n, m)⟩, f⟩)
theorem freeMonoid_convolution_and_lowCard_counts :
    (∀ m : ℕ, 1 ≤ m →
      traceCardCount (m + 1) =
        (Finset.Icc 1 m).sum (fun j => indecompTraceCount j * traceCardCount (m + 1 - j)) ∧
      planarLatCardCount (m + 1) =
        (Finset.Icc 1 m).sum (fun j => indecompLatCount j * planarLatCardCount (m + 1 - j))) ∧
    ((indecompLatCount 1 = 1 ∧ indecompLatCount 2 = 0 ∧
        indecompLatCount 3 = 1 ∧ indecompLatCount 4 = 2) ∧
      (indecompTraceCount 1 = 1 ∧ indecompTraceCount 2 = 0 ∧
        indecompTraceCount 3 = 2 ∧ indecompTraceCount 4 = 4) ∧
      (planarLatCardCount 1 = 1 ∧ planarLatCardCount 2 = 1 ∧ planarLatCardCount 3 = 1 ∧
        planarLatCardCount 4 = 2 ∧ planarLatCardCount 5 = 5) ∧
      (traceCardCount 1 = 1 ∧ traceCardCount 2 = 1 ∧ traceCardCount 3 = 1 ∧
        traceCardCount 4 = 3 ∧ traceCardCount 5 = 9)) ∧
    ((∀ n : ℕ, gridTraceImageCard n 0 = n + 1) ∧
      gridTraceImageCard 1 1 = 5 ∧
      gridTraceImageCard 2 1 = 12) := by
  sorry
end Mathoverflow485521

end
