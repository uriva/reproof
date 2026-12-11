// Hermetic kernel for the supergreen deleteUserAccount LOC rewrite
// (uriva/supergreen, src/deleteUserAccount.ts). The new code factors
// the skeleton into one helper used by all seven platforms:
//   cleanupAccountsForUser({accounts, email, userId, deleteOps,
//     unlinkAdminOp, unlinkBillingOps, onDelete, onBillingUnlink})
// which computes per-account ops via gamla sequentialMap over the
// accounts (the `opsForAccount` sibling), concatenates them in
// account order (gamla concat, modelled by `cat`), and calls the
// unchanged transactInChunks once. Each platform is now a wrapper:
// its query plus builders (deleteOps performs that platform's
// awaited pre-delete side effects -- whatsapp persist/container,
// telegram disconnect, fb stripe-cancel and interleaved fbOperations
// query -- then returns child-delete ops ending with the account
// delete; fb's billing update omits disabledAt, modelled by its own
// builder). The kernel theorem is helper unfolding (rfl given the
// identical cat nesting); correspondence stated here:
// - Account order/count: sequentialMap awaits each account in order
//   and stops at the first rejection exactly like the old for-of
//   loops (a throwing deleteOps side effect abandons later accounts
//   and the transact, in both versions). The kernel fixes two
//   accounts; arbitrary counts/orders are differentially verified
//   in supergreen (5-6 matrix accounts per platform, old vs new
//   recorded transact op sequences identical).
// - Async builders: deleteOps is awaited before the account's ops
//   are concatenated and before onDelete fires, and before the next
//   account -- the same points at which the old loops performed the
//   awaits interleaved with pushes. Tx builder calls are pure
//   constructions, so constructing a platform's ops inside its
//   deleteOps callback (rather than pushing during the loop) is
//   unobservable; op values/order are differentially verified.
// - Predicates: isAdmin/otherEmpty/isBilling are pure reads
//   (some/filter over plain query-result arrays, isSameEmail string
//   ops) computed from the same expressions in the helper; the
//   kernel quantifies them as functions and consults otherEmpty
//   only under isAdmin in both versions. hasUser models userId
//   truthiness (real userId is a UUID or undefined).
// - onDelete/onBillingUnlink callbacks (whatsapp/telegram
//   invalidated-phone lists, whatsapp PostHog capture) sit outside
//   the kernel: invoked immediately after the delete/billing ops
//   of their branch, exactly where the old push statements stood;
//   callback bodies are the old statements moved verbatim.
// - Outside the kernel and unchanged: per-platform queries,
//   transactInChunks and its chunk size, post-transact cache
//   invalidations in the whatsapp/telegram wrappers, and the
//   phoneNumbers/groups/agentSessions cleanups plus
//   deleteUserAccount orchestration (different shapes, untouched).
export function opsForAccount(
  a: number,
  hasUser: boolean,
  isAdmin: (a: number) => boolean,
  otherEmpty: (a: number) => boolean,
  isBilling: (a: number) => boolean,
  deleteOpsOf: (a: number) => number[],
  unlinkAdminOp: (a: number) => number,
  unlinkBillingOps: (a: number) => number[],
  cat: (x: number[], y: number[]) => number[],
  init: number[],
): number[] {
  return isAdmin(a)
    ? otherEmpty(a)
      ? deleteOpsOf(a)
      : hasUser
        ? isBilling(a)
          ? cat([unlinkAdminOp(a)], unlinkBillingOps(a))
          : [unlinkAdminOp(a)]
        : init
    : isBilling(a) && hasUser
      ? unlinkBillingOps(a)
      : init;
}

export function cleanupTwo(
  a0: number,
  a1: number,
  hasUser: boolean,
  isAdmin: (a: number) => boolean,
  otherEmpty: (a: number) => boolean,
  isBilling: (a: number) => boolean,
  deleteOpsOf: (a: number) => number[],
  unlinkAdminOp: (a: number) => number,
  unlinkBillingOps: (a: number) => number[],
  cat: (x: number[], y: number[]) => number[],
  init: number[],
): number[] {
  return cat(
    opsForAccount(a0, hasUser, isAdmin, otherEmpty, isBilling, deleteOpsOf, unlinkAdminOp, unlinkBillingOps, cat, init),
    opsForAccount(a1, hasUser, isAdmin, otherEmpty, isBilling, deleteOpsOf, unlinkAdminOp, unlinkBillingOps, cat, init),
  );
}
