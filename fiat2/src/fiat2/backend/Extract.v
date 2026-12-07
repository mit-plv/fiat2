Require Import fiat2.Language fiat2.Value fiat2.TypeSystem fiat2.constraint.Surface.
Require Import coqutil.Map.Interface coqutil.Map.SortedListString coqutil.Datatypes.Result.
Require fiat2.eval.Run fiat2.eval.ProviderRegistry fiat2.eval.AreaRegistry fiat2.eval.InformerCache fiat2.eval.EntityRegistry
  fiat2.eval.WindowStore fiat2.eval.FuzzySearch fiat2.eval.UserSearch fiat2.eval.DelayingQueue
  fiat2.eval.InFlightRequests fiat2.eval.MarkerGrid.
From Stdlib Require Import List String Extraction ExtrOcamlBasic ExtrOcamlNativeString ExtrOcamlZInt ExtrOcamlNatInt.
Import ListNotations.
Open Scope string_scope.

#[local] Instance tenv : map.map string type := SortedListString.map type.

Record example := {
    name : string; gstore : list (string * type); genv : list (string * type);
    source : command; target : command; queries : list value; expected : list value }.

Definition tuples (G : tenv) : list (string * type) := map.fold (fun l k t => (k, t) :: l) nil G.

Definition checked (G E : tenv) (c : command) : command :=
  match typecheck G E c with Success c => c | Failure _ => CSkip end.

Definition mk n (G E : tenv) src tgt qs ex :=
  {| name := n; gstore := tuples G; genv := tuples E; source := checked G E (elab nil src); target := checked G E tgt;
     queries := qs; expected := ex |}.

Definition examples : list example := Eval vm_compute in
  [ mk "provider_registry" ProviderRegistry.Gstore ProviderRegistry.Genv ProviderRegistry.source
      ProviderRegistry.target ProviderRegistry.run_queries ProviderRegistry.expected;
    mk "area_registry" AreaRegistry.Gstore AreaRegistry.Genv AreaRegistry.source
      AreaRegistry.target AreaRegistry.run_queries AreaRegistry.expected;
    mk "informer_cache" InformerCache.Gstore InformerCache.Genv InformerCache.source
      InformerCache.target InformerCache.run_queries InformerCache.expected;
    mk "marker_grid" MarkerGrid.Gstore MarkerGrid.Genv MarkerGrid.source
      MarkerGrid.target MarkerGrid.run_queries MarkerGrid.expected;
    mk "entity_registry" EntityRegistry.Gstore EntityRegistry.Genv EntityRegistry.source
      EntityRegistry.target EntityRegistry.run_queries EntityRegistry.expected;
    mk "window_store" WindowStore.Gstore WindowStore.Genv WindowStore.source
      WindowStore.target WindowStore.run_queries WindowStore.expected;
    mk "delaying_queue" DelayingQueue.Gstore DelayingQueue.Genv DelayingQueue.source
      DelayingQueue.target DelayingQueue.run_queries DelayingQueue.expected;
    mk "in_flight_requests" InFlightRequests.Gstore InFlightRequests.Genv InFlightRequests.source
      InFlightRequests.target InFlightRequests.run_queries InFlightRequests.expected;
    mk "fuzzy_search" FuzzySearch.Gstore FuzzySearch.Genv FuzzySearch.source
      FuzzySearch.target FuzzySearch.run_queries FuzzySearch.expected;
    mk "user_search" UserSearch.Gstore UserSearch.Genv UserSearch.source
      UserSearch.target UserSearch.run_queries UserSearch.expected ].

Definition synth (G E : list (string * type)) (e : expr) : result (type * expr) :=
  synthesize_expr (map.of_list G) (map.of_list E) e.

Set Extraction Output Directory "backend/extracted".
Extraction "extracted.ml" examples synth fiat2.eval.Run.outputs.
