import { join, juxt, pipe } from "gamla";

export function getHours(d: [number, number]): string {
  return d[0].toString().padStart(2, "0");
}

export function getMinutes(d: [number, number]): string {
  return d[1].toString().padStart(2, "0");
}

export function jsDate24Clock(d: [number, number]): string {
  return pipe(juxt(getHours, getMinutes), join(":"))(d);
}
