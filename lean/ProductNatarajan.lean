module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ProductNatarajan

universe u v w z i j

variable {X : Type u} {Y : Type v} {U : Type w} {V : Type z}

/-- A class of total concepts. -/
abbrev Class (X : Type u) (Y : Type v) := Set (X → Y)

def product (F : Class X Y) (G : Class U V) : Class (X × U) (Y × V) :=
  {h | ∃ f ∈ F, ∃ g ∈ G, h = fun p : X × U => (f p.1, g p.2)}

def fiber (F : Class X Y) (x : X) (y : Y) : Class X Y :=
  {f | f ∈ F ∧ f x = y}

def Realizes {I : Type i} (F : Class X Y) (x : I → X) (l : I → Bool → Y) :
    Prop :=
  ∀ q : I → Bool, ∃ f ∈ F, ∀ a, f (x a) = l a (q a)

def Cube {I : Type i} (F : Class X Y) (x : I → X) : Prop :=
  ∃ l : I → Bool → Y, (∀ a, l a false ≠ l a true) ∧ Realizes F x l

def Shatters (F : Class X Y) (n : ℕ) : Prop :=
  ∃ x : Fin n → X, Cube F x

def Pinned (F : Class X Y) (n : ℕ) : Prop :=
  ∃ x : X, ∃ y : Y, Shatters (fiber F x y) n

def Dimension (F : Class X Y) (n : ℕ) : Prop :=
  Shatters F n ∧ ∀ k, Shatters F k → k ≤ n

def PinnedDimension (F : Class X Y) (n : ℕ) : Prop :=
  Pinned F n ∧ ∀ k, Pinned F k → k ≤ n

theorem cube_injective {I : Type i} {F : Class X Y} {x : I → X}
    (h : Cube F x) : Function.Injective x := by
  classical
  rcases h with ⟨l, hd, hr⟩
  intro a b hab
  by_contra hn
  obtain ⟨f, _, hf⟩ := hr (fun _ => false)
  obtain ⟨g, _, hg⟩ := hr (fun k => decide (k = a))
  have h₁ : l a false = l b false := (hf a).symm.trans ((congrArg f hab).trans (hf b))
  have h₂ : l a true = l b false := by
    have hb : b ≠ a := Ne.symm hn
    simpa [hb] using (hg a).symm.trans ((congrArg g hab).trans (hg b))
  exact hd a (h₁.trans h₂.symm)

theorem realizes_reindex {I : Type i} {J : Type j} {F : Class X Y}
    {x : I → X} {l : I → Bool → Y} (h : Realizes F x l) (e : J ↪ I) :
    Realizes F (x ∘ e) (l ∘ e) := by
  classical
  intro q
  obtain ⟨f, hf, he⟩ := h (Function.extend e q (fun _ => false))
  refine ⟨f, hf, fun a => ?_⟩
  simpa only [Function.comp_apply, e.injective.extend_apply] using he (e a)

theorem cube_reindex {I : Type i} {J : Type j} {F : Class X Y} {x : I → X}
    (h : Cube F x) (e : J ↪ I) : Cube F (x ∘ e) := by
  obtain ⟨l, hd, hr⟩ := h
  exact ⟨l ∘ e, fun a => hd (e a), realizes_reindex hr e⟩

theorem shatters_mono {F H : Class X Y} {n : ℕ} (hs : Shatters F n) (h : F ⊆ H) :
    Shatters H n := by
  obtain ⟨x, l, hd, hr⟩ := hs
  exact ⟨x, l, hd, fun q => let ⟨f, hf, hm⟩ := hr q; ⟨f, h hf, hm⟩⟩

theorem pinned_shatters {F : Class X Y} {n : ℕ} (h : Pinned F n) : Shatters F n := by
  obtain ⟨_, _, hs⟩ := h
  exact shatters_mono hs (by intro f hf; exact hf.1)

theorem realizes_product_iff {I : Type i} (F : Class X Y) (G : Class U V)
    (x : I → X × U) (l : I → Bool → Y × V) :
    Realizes (product F G) x l ↔
      Realizes F (fun a => (x a).1) (fun a b => (l a b).1) ∧
      Realizes G (fun a => (x a).2) (fun a b => (l a b).2) := by
  constructor
  · intro h
    constructor
    · intro q
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hm⟩ := h q
      exact ⟨f, hf, fun a => congrArg Prod.fst (hm a)⟩
    · intro q
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, hm⟩ := h q
      exact ⟨g, hg, fun a => congrArg Prod.snd (hm a)⟩
  · rintro ⟨hF, hG⟩ q
    obtain ⟨f, hf, he⟩ := hF q
    obtain ⟨g, hg, he'⟩ := hG q
    exact ⟨(fun p => (f p.1, g p.2)), ⟨f, hf, g, hg, rfl⟩, fun a => Prod.ext (he a) (he' a)⟩

theorem realizes_pin {I : Type i} {F : Class X Y} {x : I → X}
    {l : I → Bool → Y} (hr : Realizes F x l) (p : I) (hp : l p false = l p true) :
    Realizes (fiber F (x p) (l p false)) x l := by
  intro q
  obtain ⟨f, hf, he⟩ := hr q
  refine ⟨f, ⟨hf, (he p).trans ?_⟩, he⟩
  cases h : q p with
  | false => rfl
  | true => exact hp.symm

theorem shatters_product_left {F : Class X Y} {G : Class U V} [Nonempty U]
    (hG : G.Nonempty) {n : ℕ} (h : Shatters F n) : Shatters (product F G) n := by
  classical
  let u : U := Classical.choice inferInstance
  obtain ⟨g, hg⟩ := hG
  obtain ⟨x, l, hd, hr⟩ := h
  refine ⟨fun a => (x a, u), fun a b => (l a b, g u), ?_, ?_⟩
  · exact fun a hEq => hd a (congrArg Prod.fst hEq)
  · exact (realizes_product_iff ..).2 ⟨hr, fun _ => ⟨g, hg, fun _ => rfl⟩⟩

theorem shatters_product_right {F : Class X Y} {G : Class U V} [Nonempty X]
    (hF : F.Nonempty) {n : ℕ} (h : Shatters G n) : Shatters (product F G) n := by
  classical
  let x : X := Classical.choice inferInstance
  obtain ⟨f, hf⟩ := hF
  obtain ⟨u, l, hd, hr⟩ := h
  refine ⟨fun a => (x, u a), fun a b => (f x, l a b), ?_, ?_⟩
  · exact fun a hEq => hd a (congrArg Prod.snd hEq)
  · exact (realizes_product_iff ..).2 ⟨fun _ => ⟨f, hf, fun _ => rfl⟩, hr⟩

theorem pinned_product {F : Class X Y} {G : Class U V} {a b : ℕ}
    (hF : Pinned F a) (hG : Pinned G b) : Shatters (product F G) (a + b) := by
  obtain ⟨x₀, y₀, x, l, hl, hF⟩ := hF
  obtain ⟨u₀, v₀, u, m, hm, hG⟩ := hG
  let xs : Fin a ⊕ Fin b → X × U := Sum.elim (fun i => (x i, u₀)) (fun j => (x₀, u j))
  have hs : Cube (product F G) xs := by
    let L : Fin a ⊕ Fin b → Bool → Y × V :=
      Sum.elim (fun i c => (l i c, v₀)) (fun j c => (y₀, m j c))
    refine ⟨L, ?_, ?_⟩
    · rintro (i | j) h
      · exact hl i (congrArg Prod.fst h)
      · exact hm j (congrArg Prod.snd h)
    · intro q
      obtain ⟨f, ⟨hf, hp⟩, he⟩ := hF (q ∘ Sum.inl)
      obtain ⟨g, ⟨hg, hq⟩, he'⟩ := hG (q ∘ Sum.inr)
      refine ⟨(fun p => (f p.1, g p.2)), ⟨f, hf, g, hg, rfl⟩, ?_⟩
      rintro (i | j)
      · exact Prod.ext (he i) hq
      · exact Prod.ext hp (he' j)
  exact ⟨_, cube_reindex hs (Fintype.equivFinOfCardEq (α := Fin a ⊕ Fin b) (n := a + b) (by simp)).symm.toEmbedding⟩

theorem product_upper {F : Class X Y} {G : Class U V} {n : ℕ}
    (h : Shatters (product F G) n) :
    Shatters F n ∨ Shatters G n ∨ ∃ a b, n = a + b ∧ Pinned F a ∧ Pinned G b := by
  classical
  obtain ⟨x, l, hd, hr⟩ := h
  obtain ⟨hf, hg⟩ := (realizes_product_iff ..).1 hr
  by_cases hF : ∀ a, (l a false).1 ≠ (l a true).1
  · exact Or.inl ⟨_, _, hF, hf⟩
  by_cases hG : ∀ a, (l a false).2 ≠ (l a true).2
  · exact Or.inr (Or.inl ⟨_, _, hG, hg⟩)
  obtain ⟨p, hp'⟩ := not_forall.mp hF
  obtain ⟨q, hq'⟩ := not_forall.mp hG
  have hp := not_ne_iff.mp hp'
  have hq := not_ne_iff.mp hq'
  let P : Fin n → Prop := fun a => (l a false).1 ≠ (l a true).1
  let A := {a // P a}
  let B := {a // ¬ P a}
  let eA := ((Fintype.equivFin A).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun a => P a)))
  let eB := ((Fintype.equivFin B).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun a => ¬ P a)))
  refine Or.inr (Or.inr ⟨Fintype.card A, Fintype.card B, ?_, ?_, ?_⟩)
  · have hcard := Fintype.card_congr (Equiv.sumCompl P)
    rw [Fintype.card_sum, Fintype.card_fin] at hcard
    exact hcard.symm
  · exact ⟨(x p).1, (l p false).1, _, _, fun a => ((Fintype.equivFin A).symm a).2,
      realizes_reindex (realizes_pin hf p hp) eA⟩
  · refine ⟨(x q).2, (l q false).2, _, _, ?_,
      realizes_reindex (realizes_pin hg q hq) eB⟩
    intro a h
    have ha := ((Fintype.equivFin B).symm a).2
    exact hd (eB a) (Prod.ext (not_ne_iff.mp ha) h)

/-- Exact attainable-size law; no finiteness hypotheses on domains, labels or classes. -/
theorem product_iff {F : Class X Y} {G : Class U V} [Nonempty X] [Nonempty U]
    (hF : F.Nonempty) (hG : G.Nonempty) (n : ℕ) :
    Shatters (product F G) n ↔
      Shatters F n ∨ Shatters G n ∨ ∃ a b, n = a + b ∧ Pinned F a ∧ Pinned G b := by
  refine ⟨product_upper, ?_⟩
  rintro (h | h | ⟨a, b, rfl, ha, hb⟩)
  · exact shatters_product_left hG h
  · exact shatters_product_right hF h
  · exact pinned_product ha hb

theorem product_dimension {F : Class X Y} {G : Class U V} [Nonempty X] [Nonempty U]
    (hF : F.Nonempty) (hG : G.Nonempty) {d e p q : ℕ}
    (hd : Dimension F d) (he : Dimension G e)
    (hp : PinnedDimension F p) (hq : PinnedDimension G q) :
    Dimension (product F G) (max (max d e) (p + q)) := by
  constructor
  · rcases le_total (max d e) (p + q) with h | h
    · rw [max_eq_right h]
      exact pinned_product hp.1 hq.1
    · rw [max_eq_left h]
      rcases le_total d e with h' | h'
      · rw [max_eq_right h']
        exact shatters_product_right hF he.1
      · rw [max_eq_left h']
        exact shatters_product_left hG hd.1
  · intro k hk
    rcases product_upper hk with h | h | ⟨a, b, rfl, ha, hb⟩
    · exact (hd.2 k h).trans ((le_max_left d e).trans (le_max_left ..))
    · exact (he.2 k h).trans ((le_max_right d e).trans (le_max_left ..))
    · exact (Nat.add_le_add (hp.2 a ha) (hq.2 b hb)).trans (le_max_right ..)


theorem pinned_zero {F : Class X Y} [Nonempty X] (hF : F.Nonempty) : Pinned F 0 := by
  classical
  let x : X := Classical.choice inferInstance
  obtain ⟨f, hf⟩ := hF
  exact ⟨x, f x, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun _ => ⟨f, ⟨hf, rfl⟩, fun a => Fin.elim0 a⟩⟩

theorem pin_succ {F : Class X Y} {n : ℕ} (h : Shatters F (n + 1)) : Pinned F n := by
  obtain ⟨x, l, hd, hr⟩ := h
  refine ⟨x 0, l 0 false, x ∘ Fin.succ, l ∘ Fin.succ, fun i => hd i.succ, ?_⟩
  intro q
  obtain ⟨f, hf, he⟩ := hr (Fin.cases false q)
  exact ⟨f, ⟨hf, he 0⟩, fun i => he i.succ⟩

theorem pinned_dimension_exists {F : Class X Y} [Nonempty X] (hF : F.Nonempty)
    {d : ℕ} (hd : Dimension F d) : ∃ p, PinnedDimension F p := by
  classical
  refine ⟨Nat.findGreatest (Pinned F) d, Nat.findGreatest_spec (Nat.zero_le _) (pinned_zero hF), ?_⟩
  exact fun k hk => Nat.le_findGreatest (hd.2 k (pinned_shatters hk)) hk

theorem pinned_interval {F : Class X Y} {d p : ℕ}
    (hd : Dimension F d) (hp : PinnedDimension F p) : d - 1 ≤ p ∧ p ≤ d := by
  refine ⟨?_, hd.2 p (pinned_shatters hp.1)⟩
  cases d with
  | zero => exact Nat.zero_le _
  | succ d => exact hp.2 d (pin_succ hd.1)

theorem sharp_bounds {F : Class X Y} {G : Class U V} [Nonempty X] [Nonempty U]
    (hF : F.Nonempty) (hG : G.Nonempty) {a b : ℕ}
    (ha : Dimension F a) (hb : Dimension G b) :
    ∃ c, Dimension (product F G) c ∧
      max (max a b) ((a - 1) + (b - 1)) ≤ c ∧ c ≤ a + b := by
  obtain ⟨p, hp⟩ := pinned_dimension_exists hF ha
  obtain ⟨q, hq⟩ := pinned_dimension_exists hG hb
  have ⟨hl, hu⟩ := pinned_interval ha hp
  have ⟨hl', hu'⟩ := pinned_interval hb hq
  refine ⟨_, product_dimension hF hG ha hb hp hq, ?_, ?_⟩
  · exact max_le_max le_rfl (Nat.add_le_add hl hl')
  · exact max_le (max_le (Nat.le_add_right a b) (Nat.le_add_left b a)) (Nat.add_le_add hu hu')

/-- Every Boolean function on the free sites, extended by zero elsewhere. -/
def freeClass (s : Finset X) : Class X Bool :=
  {f | ∀ x ∉ s, f x = false}

theorem free_nonempty (s : Finset X) : (freeClass s).Nonempty :=
  ⟨fun _ => false, fun _ _ => rfl⟩

theorem free_dimension (s : Finset X) : Dimension (freeClass s) s.card := by
  classical
  constructor
  · let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let x : Fin s.card → X := fun i => (e i).1
    have hx : Function.Injective x := fun a b h => e.injective (Subtype.ext h)
    refine ⟨x, fun _ b => b, fun _ => Bool.false_ne_true, ?_⟩
    intro q
    refine ⟨Function.extend x q (fun _ => false), ?_, hx.extend_apply q (fun _ => false)⟩
    intro a ha
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact ha (e i).2
  · rintro n ⟨x, h⟩
    have hx := cube_injective h
    obtain ⟨l, hd, hr⟩ := h
    have hs (i : Fin n) : x i ∈ s := by
      by_contra hn
      obtain ⟨f, hf, h₀⟩ := hr (fun _ => false)
      obtain ⟨g, hg, h₁⟩ := hr (fun _ => true)
      exact hd i ((h₀ i).symm.trans ((hf _ hn).trans ((hg _ hn).symm.trans (h₁ i))))
    have hcard := Fintype.card_le_of_injective (fun i => (⟨x i, hs i⟩ : s))
      (fun _ _ hEq => hx (congrArg Subtype.val hEq))
    simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

theorem pinned_free_with_fixed [DecidableEq X] (s : Finset X) {x : X} (hx : x ∉ s) :
    PinnedDimension (freeClass s) s.card := by
  have hd := free_dimension s
  refine ⟨⟨x, false, shatters_mono hd.1 ?_⟩, fun k hk => hd.2 k (pinned_shatters hk)⟩
  intro f hf
  exact ⟨hf, hf x hx⟩

theorem full_cube_low (d : ℕ) :
    ∃ F : Class (Fin (d + 1)) Bool, F.Nonempty ∧ Dimension F (d + 1) ∧ PinnedDimension F d := by
  let s : Finset (Fin (d + 1)) := Finset.univ
  have hs : s.card = d + 1 := by simp [s]
  have hd : Dimension (freeClass s) (d + 1) := by simpa only [hs] using free_dimension s
  refine ⟨freeClass s, free_nonempty s, hd, pin_succ hd.1, ?_⟩
  rintro n ⟨x, y, h⟩
  have h' : Shatters (freeClass (s.erase x)) n := by
    obtain ⟨u, l, hl, hr⟩ := h
    refine ⟨u, l, hl, ?_⟩
    intro q
    obtain ⟨f, hf, hq⟩ := hr q
    have hfree : (fun a => if a = x then false else f a) ∈ freeClass (s.erase x) := by
      intro a ha
      by_cases hax : a = x
      · simp [hax]
      · exact False.elim (ha (Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩))
    refine ⟨_, hfree, fun i => ?_⟩
    have hix : u i ≠ x := by
      intro hix
      obtain ⟨f₀, hf₀, h₀⟩ := hr (fun _ => false)
      obtain ⟨f₁, hf₁, h₁⟩ := hr (fun _ => true)
      exact hl i ((h₀ i).symm.trans (by rw [hix, hf₀.2, ← hf₁.2, ← hix, h₁ i]))
    simpa [hix] using hq i
  have ht := (free_dimension (s.erase x)).2 n h'
  simpa [Finset.card_erase_of_mem (show x ∈ s by exact Finset.mem_univ x), hs] using ht

theorem full_cube_high (d : ℕ) :
    ∃ F : Class (Fin (d + 1)) Bool, F.Nonempty ∧ Dimension F d ∧ PinnedDimension F d := by
  let s : Finset (Fin (d + 1)) := Finset.univ.erase 0
  have hs : s.card = d := by simp [s, Finset.card_erase_of_mem (Finset.mem_univ _)]
  refine ⟨freeClass s, free_nonempty s, ?_, ?_⟩
  · simpa only [hs] using free_dimension s
  · simpa only [hs] using pinned_free_with_fixed s (x := 0) (Finset.notMem_erase _ _)

theorem binary_class_with_pin (d p : ℕ) (hl : d - 1 ≤ p) (hu : p ≤ d) :
    ∃ n : ℕ, ∃ F : Class (Fin (n + 1)) Bool, F.Nonempty ∧
      Dimension F d ∧ PinnedDimension F p := by
  by_cases h : p = d
  · subst p
    exact ⟨d, full_cube_high d⟩
  · cases d with
    | zero => omega
    | succ d =>
      have he : p = d := by omega
      subst p
      exact ⟨d, full_cube_low d⟩

theorem every_value (a b c : ℕ)
    (hl : max (max a b) ((a - 1) + (b - 1)) ≤ c) (hu : c ≤ a + b) :
    ∃ n m : ℕ, ∃ F : Class (Fin (n + 1)) Bool, ∃ G : Class (Fin (m + 1)) Bool,
      F.Nonempty ∧ G.Nonempty ∧ Dimension F a ∧ Dimension G b ∧
        Dimension (product F G) c := by
  let p := min a (c - (b - 1))
  let q := c - p
  have ha : a ≤ c := (le_max_left a b).trans ((le_max_left ..).trans hl)
  have hb : b ≤ c := (le_max_right a b).trans ((le_max_left ..).trans hl)
  have hab : (a - 1) + (b - 1) ≤ c := (le_max_right ..).trans hl
  have hp : a - 1 ≤ p ∧ p ≤ a := by dsimp [p]; omega
  have hq : b - 1 ≤ q ∧ q ≤ b := by dsimp [q, p]; omega
  have hsum : p + q = c := by dsimp [q, p]; omega
  obtain ⟨n, F, hF, hd, hf⟩ := binary_class_with_pin a p hp.1 hp.2
  obtain ⟨m, G, hG, he, hg⟩ := binary_class_with_pin b q hq.1 hq.2
  refine ⟨n, m, F, G, hF, hG, hd, he, ?_⟩
  simpa only [hsum, max_eq_right (max_le ha hb)] using product_dimension hF hG hd he hf hg

end ProductNatarajan

#print axioms ProductNatarajan.product_iff
#print axioms ProductNatarajan.product_dimension
#print axioms ProductNatarajan.sharp_bounds
#print axioms ProductNatarajan.full_cube_low
#print axioms ProductNatarajan.full_cube_high
#print axioms ProductNatarajan.every_value
